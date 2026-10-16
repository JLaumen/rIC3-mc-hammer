use crate::{
    McBlCertificate,
    frontend::aig::{AigFrontend, certifaiger_check},
    transys::Transys,
};
use ::aig::Aig;
use anyhow::bail;
use log::{error, info};
use logicrs::VarSymbols;
use std::{
    fmt::Display,
    path::{Path, PathBuf},
};

pub mod aig;

pub trait Frontend: Send {
    fn ts(&mut self) -> (Transys, VarSymbols);

    /// Fails if this model's proofs cannot be written as certificates.
    fn validate_bl_proof(&self) -> anyhow::Result<()> {
        Ok(())
    }

    fn bl_certificate(&mut self, cert: McBlCertificate) -> Box<dyn Display>;

    fn certify(&mut self, model: &Path, cert: &Path) -> bool;
}

pub fn certificate_check(model: &PathBuf, certificate: impl AsRef<Path>) -> bool {
    let res = match model.extension() {
        Some(ext) if (ext == "aig") | (ext == "aag") => certifaiger_check(model, certificate),
        _ => {
            unreachable!();
        }
    };
    if res {
        info!("certificate verification passed");
    } else {
        error!("certificate verification failed");
    }
    res
}

pub fn frontend_from_model(model: &PathBuf) -> anyhow::Result<Box<dyn Frontend>> {
    let frontend: Box<dyn Frontend> = match model.extension() {
        Some(ext) if (ext == "aig") | (ext == "aag") => {
            let aig = Aig::try_from_file(model)?;
            if aig.justice.len() > 1 {
                bail!(
                    "multiple justice properties are unsupported by this engine; use the general \
                     engine"
                );
            }
            if !aig.justice.is_empty() && !aig.bads.is_empty() {
                bail!(
                    "mixed safety and liveness properties are unsupported by this engine; use the \
                     general engine"
                );
            }
            Box::new(AigFrontend::new(aig))
        }
        _ => {
            bail!("Unsupported file format. Supported extensions are: .aig, .aag.");
        }
    };
    Ok(frontend)
}
