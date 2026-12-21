use crate::logger_init;
use aig::Aig;
use anyhow::{Context, bail};
use clap::{ArgAction, Parser};
use log::{Level, info};
use rIC3::{
    Engine, McBlCertificate, McCertificate, McResult, McState,
    config::EngineConfig,
    create_bl_engine,
    frontend::{Frontend, aig::AigFrontend, certificate_check, frontend_from_model},
    general::General,
    portfolio::Portfolio,
    tracer::{CertTracerIf, LogTracer, StateTracerIf, TracerIf},
    transys::TransysIf,
    ui::UiRenderer,
    utils::install_interrupt_handler,
};
use std::{
    fs,
    path::PathBuf,
    process::exit,
    sync::{Arc, Mutex},
};

#[derive(Parser, Debug, Clone)]
pub struct CheckConfig {
    /// AIGER model, binary (.aig) or ASCII (.aag)
    pub model: PathBuf,

    /// Write the certificate to this file: a witness circuit (UNSAT) or a counterexample trace (SAT)
    #[arg(long)]
    pub cert: Option<PathBuf>,

    /// Check the certificate with the program in $CERTIFAIGER, or with a Docker image if it is unset
    #[arg(long, default_value_t = false)]
    pub certify: bool,

    /// Print the counterexample trace if a property is violated
    #[arg(long, default_value_t = false)]
    pub cex: bool,

    /// Show the terminal UI; use false in scripts
    #[arg(long = "ui", action = ArgAction::Set, default_value_t = true)]
    pub ui: bool,

    /// Currently has no effect
    #[arg(long, default_value_t = false)]
    pub interrupt_statistic: bool,
}

impl CheckConfig {
    fn need_cert(&self) -> bool {
        self.cert.is_some() || self.certify || self.cex
    }
}

struct CertTracer {
    frontend: Mutex<Box<dyn Frontend>>,
    chk: CheckConfig,
    /// Why the first failed certificate could not be written or checked.
    error: Arc<Mutex<Option<anyhow::Error>>>,
}

impl CertTracer {
    /// Writes, prints, and checks `cert` as requested; a proof only when one is requested
    /// (`--cex` alone asks for counterexamples).
    fn output(&mut self, cert: &McBlCertificate) -> anyhow::Result<()> {
        let is_sat = cert.is_sat();
        let frontend = self.frontend.get_mut().unwrap();
        if !is_sat {
            if self.chk.cert.is_none() && !self.chk.certify {
                return Ok(());
            }
            frontend.validate_bl_proof()?;
        }
        let cert = frontend.bl_certificate(cert.clone());
        let cert = format!("{cert}");
        if let Some(cert_path) = &self.chk.cert {
            fs::write(cert_path, &cert).unwrap();
        }
        if self.chk.cex && is_sat {
            println!("{cert}");
        }
        if self.chk.certify {
            let tmp_cert;
            let cert_path = match &self.chk.cert {
                Some(path) => path.as_path(),
                None => {
                    tmp_cert = tempfile::NamedTempFile::new().unwrap();
                    fs::write(tmp_cert.path(), &cert).unwrap();
                    tmp_cert.path()
                }
            };
            if !certificate_check(&self.chk.model, cert_path) {
                bail!("certificate verification failed");
            }
        }
        Ok(())
    }
}

impl TracerIf for CertTracer {}

#[intertrait::cast_to]
impl CertTracerIf for CertTracer {
    fn trace_cert(&mut self, c: &McCertificate) {
        let McCertificate::Bl(cert) = c;
        if let Err(error) = self.output(cert) {
            self.error.lock().unwrap().get_or_insert(error);
        }
    }
}

/// Prints the result of each property as it is decided, when the engine checks them apart.
struct ResultTracer;

impl TracerIf for ResultTracer {}

#[intertrait::cast_to]
impl StateTracerIf for ResultTracer {
    fn trace_state(&mut self, prop: usize, state: McState) {
        if let McState::Finished(res) = state {
            match res {
                McResult::UNSAT => println!("UNSAT(p{prop})"),
                McResult::SAT(_) => println!("SAT(p{prop})"),
                McResult::Unknown(_) => println!("UNKNOWN(p{prop})"),
            }
        }
    }
}

pub fn check(mut chk: CheckConfig, cfg: EngineConfig) -> anyhow::Result<()> {
    logger_init(chk.ui.then_some(Level::Warn));
    if !chk.model.exists() {
        bail!("{} not found", chk.model.display());
    }
    chk.model = chk
        .model
        .canonicalize()
        .with_context(|| format!("failed to resolve model file: {}", chk.model.display()))?;
    info!("the model to be checked: {}", chk.model.display());

    let tui = chk.ui.then(|| UiRenderer::new(cfg.as_ref())).flatten();
    let (frontend, mut engine, together) = engine(&chk.model, &cfg)?;
    let is_portfolio = cfg.is_portfolio();

    if !is_portfolio {
        engine.add_tracer(Box::new(LogTracer::new(cfg.as_ref())));
        if let Some(tui) = tui.clone() {
            engine.add_tracer(Box::new(tui));
        }
    }
    if let Some(tui) = tui.clone() {
        engine.set_ui(tui);
    }
    if !together {
        engine.add_tracer(Box::new(ResultTracer));
    }
    let cert_error = Arc::default();
    if chk.need_cert() {
        engine.add_tracer(Box::new(CertTracer {
            frontend: Mutex::new(frontend),
            chk,
            error: Arc::clone(&cert_error),
        }));
    }

    let res = if is_portfolio {
        engine.check()
    } else {
        let interrupt = install_interrupt_handler(engine.get_ctrl());
        let res = engine.check();
        engine.statistic();
        if interrupt.is_interrupted() {
            if let Some(tui) = tui {
                tui.finish(McResult::Unknown(None));
            }
            exit(130);
        }
        res
    };
    if let Some(error) = cert_error.lock().unwrap().take() {
        return Err(error);
    }
    let checked: Vec<_> = if cfg.prop.is_empty() {
        res.to_vec()
    } else {
        cfg.prop.iter().map(|&p| res[p]).collect()
    };
    println!("{}", verdict(&checked));
    Ok(())
}

/// A frontend, an engine on it, and whether the engine checks all properties together.
type Setup = (Box<dyn Frontend>, Box<dyn Engine>, bool);

/// The frontend of `model` and the engine `cfg` on it, and whether the engine checks all
/// properties together, reporting only the verdict on all of them.
fn engine(model: &PathBuf, cfg: &EngineConfig) -> anyhow::Result<Setup> {
    if let EngineConfig::General(gcfg) = cfg {
        if !model
            .extension()
            .is_some_and(|ext| ext == "aig" || ext == "aag")
        {
            bail!("the general engine requires an AIGER model (.aig or .aag)");
        }
        if !gcfg.prop.is_empty() {
            bail!(
                "the general engine checks all safety and justice properties; --prop is unsupported"
            );
        }
        let mut frontend = AigFrontend::new_general(Aig::try_from_file(model)?);
        let sizes = frontend.justice_sizes();
        let fairness = frontend.fairness_size();
        let (ts, _) = frontend.ts();
        info!(
            "origin ts has {}; {} justice groups and {} fairness signals",
            ts.statistic(),
            sizes.len(),
            fairness
        );
        let engine = General::new(gcfg.clone(), ts, sizes, fairness);
        return Ok((Box::new(frontend), Box::new(engine), true));
    }
    let mut frontend = frontend_from_model(model)?;
    let (mut ts, symbols) = frontend.ts();
    info!("origin ts has {}", ts.statistic());
    if !ts.justice.is_empty() && !cfg.is_liveness() && !cfg.is_portfolio() {
        bail!("liveness properties require the rlive, l2s, or general engine, or the portfolio");
    }
    if ts.justice.is_empty() && cfg.is_liveness() {
        bail!("the {} engine requires a justice property", cfg.as_ref());
    }
    // Engines check one property: several bad properties are checked together, as their
    // disjunction, unless `--prop` selects one. The frontend keeps them apart, so a
    // counterexample names the one it violates.
    let together = ts.bad.len() > 1 && cfg.prop.is_empty();
    if together {
        ts.compress_bads();
    }
    let engine: Box<dyn Engine> = match cfg.clone() {
        EngineConfig::Portfolio(pcfg) => Box::new(Portfolio::new(ts, symbols, pcfg)?),
        _ => create_bl_engine(cfg.clone(), ts, symbols),
    };
    Ok((frontend, engine, together))
}

/// The verdict on all checked properties, the last line of the output: `SAT` if one of them
/// is violated, `UNSAT` if all hold, `UNKNOWN` otherwise.
fn verdict(results: &[McResult]) -> &'static str {
    if results.iter().any(McResult::is_sat) {
        "SAT"
    } else if results.iter().all(McResult::is_unsat) {
        "UNSAT"
    } else {
        "UNKNOWN"
    }
}
