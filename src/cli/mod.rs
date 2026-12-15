mod check;

use crate::cli::check::CheckConfig;
use clap::{Parser, Subcommand};
use rIC3::config::EngineConfig;

/// rIC3-mc-hammer: certifying model checking of safety and liveness properties of AIGER circuits
#[derive(Parser, Debug, Clone)]
#[command(
    version,
    about,
    after_help = "Copyright (C) 2023 - Present, Yuheng Su <gipsyh.icu@gmail.com>. All rights reserved."
)]
pub struct Cli {
    #[command(subcommand)]
    pub command: Commands,
}

#[derive(Subcommand, Debug, Clone)]
pub enum Commands {
    /// Verify properties for AIGER files
    Check {
        #[command(flatten)]
        chk: CheckConfig,

        #[command(subcommand)]
        cfg: EngineConfig,
    },
}

pub fn cli_main() -> anyhow::Result<()> {
    let cli = Cli::parse();
    match cli.command {
        Commands::Check { chk, cfg } => check::check(chk, cfg),
    }
}
