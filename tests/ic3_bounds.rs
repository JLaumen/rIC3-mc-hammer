mod common;

use common::{Bad, counter};
use std::{io::Write, process::Command};

/// 8-bit counter from zero; bad when equal to `bad`, i.e. at depth `bad`.
fn counter_model(bad: u8) -> tempfile::NamedTempFile {
    let mut model = tempfile::Builder::new().suffix(".aag").tempfile().unwrap();
    model
        .write_all(counter(8, None, &[Bad::Eq(bad.into())]).as_bytes())
        .unwrap();
    model
}

fn run_cli(bad: u8, args: &[&str]) -> String {
    let model = counter_model(bad);
    let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .arg("check")
        .arg(model.path())
        .args(["--ui", "false"])
        .args(args)
        .env("RUST_LOG", "info")
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(
        output.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    stdout
}

#[test]
fn ic3_reports_reached_bound_without_proof() {
    let stdout = run_cli(3, &["ic3", "--end", "2"]);
    assert!(stdout.contains("\nUNKNOWN(p0)\n"), "{stdout}");
    // The verdict on all properties comes last, after the log.
    assert!(stdout.ends_with("\nUNKNOWN\n"), "{stdout}");
    assert!(
        stdout.contains("IC3 reached bound 2, stopping search"),
        "{stdout}"
    );
    assert!(!stdout.contains("proved prop"), "{stdout}");
    let progress: Vec<_> = stdout
        .lines()
        .filter_map(|line| line.split_once("IC3 checking prop 0 at "))
        .map(|(_, rest)| rest)
        .collect();
    assert_eq!(progress, ["bound 0", "bound 1", "bound 2"], "{stdout}");
    assert!(
        stdout.contains("IC3 finished prop 0 with unknown at bound 2"),
        "{stdout}"
    );
}

#[test]
fn ic3_keeps_counterexamples_found_beyond_the_bound() {
    // Obligations may hit a counterexample deeper than --end before the bound completes.
    let stdout = run_cli(127, &["--cex", "ic3", "--end", "99"]);
    assert!(
        stdout.contains("IC3 found a counterexample for prop 0 at depth 127"),
        "{stdout}"
    );
    assert!(stdout.contains("\nSAT(p0)\n"), "{stdout}");
    assert!(stdout.ends_with("\nSAT\n"), "{stdout}");
    assert!(!stdout.contains("reached bound"), "{stdout}");
}

#[test]
fn ic3_time_limit_zero_completes_no_depth() {
    let stdout = run_cli(0, &["ic3", "--end", "0", "--time-limit", "0"]);
    assert!(stdout.contains("\nUNKNOWN(p0)\n"), "{stdout}");
    assert!(
        stdout.contains("IC3 finished prop 0 with unknown")
            && !stdout.contains("with unknown at bound"),
        "{stdout}"
    );
}

#[test]
fn unknown_does_not_request_a_certificate() {
    for engine_args in [&["ic3", "--end", "2"], &["bmc", "--end", "2"]] {
        let run = |prefix: &[&str]| run_cli(3, &[prefix, engine_args].concat());
        for option in ["--cex", "--certify"] {
            let stdout = run(&[option]);
            assert!(stdout.contains("\nUNKNOWN(p0)\n"), "{stdout}");
        }
        let dir = tempfile::tempdir().unwrap();
        let cert = dir.path().join("bounded.cert");
        let stdout = run(&["--cert", cert.to_str().unwrap()]);
        assert!(stdout.contains("\nUNKNOWN(p0)\n"), "{stdout}");
        assert!(!cert.exists(), "UNKNOWN must not create a certificate");
    }
}
