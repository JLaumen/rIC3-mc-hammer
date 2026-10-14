mod common;

use common::{Bad, counter};
use nix::{
    sys::signal::{Signal, killpg},
    unistd::Pid,
};
use std::{
    fs,
    io::Write,
    os::unix::process::CommandExt,
    process::{Command, Stdio},
    thread,
    time::{Duration, Instant},
};

/// 4-bit saturating counter: increments up to 10; bad when > 10 (UNSAT).
fn safe_counter() -> String {
    counter(4, Some(10), &[Bad::Gt(10)])
}

/// 4-bit wrapping counter from 0; bad when equal to 11 (SAT at depth 11).
fn unsafe_counter() -> String {
    counter(4, None, &[Bad::Eq(11)])
}

/// 28-bit counter from 0; bad at 2^28 - 2 (cannot be decided within 1s).
fn timeout_counter() -> String {
    counter(28, None, &[Bad::Eq((1 << 28) - 2)])
}

fn run_portfolio(model_content: &str, args: &[&str], watchdog: Duration) -> (bool, String, String) {
    let mut model = tempfile::Builder::new().suffix(".aag").tempfile().unwrap();
    model.write_all(model_content.as_bytes()).unwrap();

    let mut command = Command::new(env!("CARGO_BIN_EXE_ric3"));
    command
        .arg("check")
        .arg(model.path())
        .args(["--ui", "false"])
        .args(args)
        .env("RUST_LOG", "off")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .process_group(0);

    let start = Instant::now();
    let mut child = command.spawn().unwrap();
    loop {
        if child.try_wait().unwrap().is_some() {
            break;
        }
        if start.elapsed() >= watchdog {
            let _ = killpg(Pid::from_raw(child.id() as i32), Signal::SIGKILL);
            let _ = child.kill();
            let output = child.wait_with_output().unwrap();
            panic!(
                "portfolio timed out after {:?} (possible IPC hang)\nstdout:\n{}\nstderr:\n{}",
                watchdog,
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr),
            );
        }
        thread::sleep(Duration::from_millis(20));
    }

    let output = child.wait_with_output().unwrap();
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

#[test]
fn portfolio_proves_safe_with_cert() {
    let dir = tempfile::tempdir().unwrap();
    let cert = dir.path().join("safe.cert");
    let (ok, stdout, stderr) = run_portfolio(
        &safe_counter(),
        &[
            "--cert",
            cert.to_str().unwrap(),
            "portfolio",
            "--time-limit",
            "15",
        ],
        Duration::from_secs(25),
    );
    assert!(ok, "stdout:\n{stdout}\nstderr:\n{stderr}");
    assert_eq!(stdout, "UNSAT(p0)\nUNSAT\n", "stderr:\n{stderr}");
    assert!(
        fs::metadata(&cert).is_ok_and(|m| m.len() > 0),
        "expected non-empty proof certificate at {}",
        cert.display()
    );
}

#[test]
fn portfolio_refutes_unsafe_with_cert() {
    let dir = tempfile::tempdir().unwrap();
    let cert = dir.path().join("unsafe.cex");
    let (ok, stdout, stderr) = run_portfolio(
        &unsafe_counter(),
        &[
            "--cert",
            cert.to_str().unwrap(),
            "portfolio",
            "--time-limit",
            "15",
        ],
        Duration::from_secs(25),
    );
    assert!(ok, "stdout:\n{stdout}\nstderr:\n{stderr}");
    assert_eq!(stdout, "SAT(p0)\nSAT\n", "stderr:\n{stderr}");
    assert!(
        fs::metadata(&cert).is_ok_and(|m| m.len() > 0),
        "expected non-empty counterexample witness at {}",
        cert.display()
    );
}

#[test]
fn portfolio_share_lemma_proves_safe() {
    let (ok, stdout, stderr) = run_portfolio(
        &safe_counter(),
        &["portfolio", "--share-lemma", "--time-limit", "15"],
        Duration::from_secs(25),
    );
    assert!(ok, "stdout:\n{stdout}\nstderr:\n{stderr}");
    assert_eq!(stdout, "UNSAT(p0)\nUNSAT\n", "stderr:\n{stderr}");
}

#[test]
fn portfolio_timeout_with_cert_returns_unknown_without_panic() {
    let dir = tempfile::tempdir().unwrap();
    let cert = dir.path().join("timeout.cert");
    let (ok, stdout, stderr) = run_portfolio(
        &timeout_counter(),
        &[
            "--cert",
            cert.to_str().unwrap(),
            "portfolio",
            "--time-limit",
            "1",
        ],
        Duration::from_secs(15),
    );
    assert!(ok, "stdout:\n{stdout}\nstderr:\n{stderr}");
    assert_eq!(stdout, "UNKNOWN(p0)\nUNKNOWN\n", "stderr:\n{stderr}");
    assert!(
        !cert.exists(),
        "certificate file should not be written when result is UNKNOWN"
    );
}
