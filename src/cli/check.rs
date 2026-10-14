use crate::logger_init;
use anyhow::{Context, bail};
use clap::{ArgAction, Parser};
use log::{Level, info};
use rIC3::{
    Engine, McCertificate, McResult, McState,
    config::EngineConfig,
    create_bl_engine,
    frontend::{Frontend, certificate_check, frontend_from_model},
    portfolio::Portfolio,
    tracer::{CertTracerIf, LogTracer, StateTracerIf, TracerIf},
    transys::TransysIf,
    ui::UiRenderer,
    utils::install_interrupt_handler,
};
use std::{fs, path::PathBuf, process::exit, sync::Mutex};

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
}

impl TracerIf for CertTracer {}

#[intertrait::cast_to]
impl CertTracerIf for CertTracer {
    fn trace_cert(&mut self, c: &McCertificate) {
        let McCertificate::Bl(cert) = c;
        let is_sat = cert.is_sat();
        let frontend = self.frontend.get_mut().unwrap();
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
            assert!(certificate_check(&self.chk.model, cert_path));
        }
    }
}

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
    let mut frontend = frontend_from_model(&chk.model)?;
    let is_portfolio = cfg.is_portfolio();
    let mut engine: Box<dyn Engine> = match cfg.clone() {
        EngineConfig::Portfolio(pcfg) => {
            let (ts, symbols) = frontend.ts();
            info!("origin ts has {}", ts.statistic());
            Box::new(Portfolio::new(ts, symbols, pcfg)?)
        }
        _ => {
            let (ts, symbols) = frontend.ts();
            info!("origin ts has {}", ts.statistic());
            create_bl_engine(cfg.clone(), ts, symbols)
        }
    };

    if !is_portfolio {
        engine.add_tracer(Box::new(LogTracer::new(cfg.as_ref())));
        if let Some(tui) = tui.clone() {
            engine.add_tracer(Box::new(tui));
        }
    }
    if let Some(tui) = tui.clone() {
        engine.set_ui(tui);
    }
    engine.add_tracer(Box::new(ResultTracer));
    if chk.need_cert() {
        engine.add_tracer(Box::new(CertTracer {
            frontend: Mutex::new(frontend),
            chk,
        }));
    }

    if is_portfolio {
        engine.check();
    } else {
        let interrupt = install_interrupt_handler(engine.get_ctrl());
        engine.check();
        engine.statistic();
        if interrupt.is_interrupted() {
            if let Some(tui) = tui {
                tui.finish(McResult::Unknown(None));
            }
            exit(130);
        }
    }
    Ok(())
}
