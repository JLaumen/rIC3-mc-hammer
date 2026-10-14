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
            let aig = Aig::from_file(model);
            Box::new(AigFrontend::new(aig))
        }
        _ => {
            bail!("Unsupported file format. Supported extensions are: .aig, .aag.");
        }
    };
    Ok(frontend)
}
