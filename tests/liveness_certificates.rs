//! Set CERTIFAIGER to a checker command accepting `<model> <certificate>` and
//! returning success only after all SAT obligations are UNSAT (e.g. the
//! Certifaiger `check` script). The bare circuit-generating `certifaiger` binary
//! is not a complete checker. Without this variable, status and AIGER structure
//! are checked; external acceptance and mutation tests require the checker.
//! Set AIGSIM (or CERTIFAIGER_BIN containing aigsim) to validate SAT witnesses
//! with the upstream AIGER simulator as well.

mod common;

use common::*;

use aig::Aig;
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::{Duration, Instant},
};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/liveness")
        .join(format!("{name}.aag"))
}

fn run_engine(name: &str, engine: &[&str], preproc: bool, certificate: Option<&Path>) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_ric3"));
    command
        .arg("check")
        .arg(fixture(name))
        .args(["--ui", "false"])
        .env("RUST_LOG", "info");
    if let Some(path) = certificate {
        command.arg("--cert").arg(path);
    }
    let output = command
        .args(engine)
        .args(["--preproc", if preproc { "true" } else { "false" }])
        .output()
        .expect("run rIC3");
    assert!(
        output.status.success(),
        "{name}, engine={engine:?}, preproc={preproc}: {}",
        output_text(&output)
    );
    assert!(
        !String::from_utf8_lossy(&output.stderr).contains("panicked at"),
        "{name}, engine={engine:?}: a worker panicked: {}",
        output_text(&output)
    );
    output
}

/// Pairs of a witness's intervened literal and its target.
type Pairs = Vec<(usize, usize)>;

/// The `INTERVENTION` pairs of an ASCII witness and those its symbol table repeats
/// (`… < target`, read by Caketaiger), sorted.
fn interventions(path: &Path) -> (Pairs, Pairs) {
    let text = std::fs::read_to_string(path).unwrap();
    let lit = |s: &str| s.parse::<usize>().unwrap();
    let inputs = lit(text.split_whitespace().nth(2).unwrap());
    let (_, after) = text.split_once("\nINTERVENTION ").unwrap();
    let pair = |l: &str| l.split_once(' ').map(|(c, t)| (lit(c), lit(t))).unwrap();
    let mut comment: Vec<_> = after.lines().skip(1).map(pair).collect();
    let mut symbols: Vec<_> = (text.lines())
        .take_while(|l| *l != "c")
        .filter_map(|l| {
            let (name, target) = l.split_once(" < ")?;
            let (kind, index) = name.split_once(' ').map_or(name, |(n, _)| n).split_at(1);
            let offset = if kind == "l" { inputs } else { 0 };
            Some((2 * (offset + lit(index) + 1), lit(target)))
        })
        .collect();
    comment.sort();
    symbols.sort();
    (comment, symbols)
}

fn assert_proved(name: &str) {
    for engine in ["rlive", "l2s"] {
        assert_proved_with_engine(name, &[engine]);
    }
}

fn assert_proved_with_engine(name: &str, engine: &[&str]) {
    for preproc in [false, true] {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("proof.aag");
        let output = run_engine(name, engine, preproc, Some(&path));
        assert!(
            String::from_utf8_lossy(&output.stdout).ends_with("UNSAT\n"),
            "{name}, engine={engine:?}, preproc={preproc}: {}",
            output_text(&output)
        );
        let proof = Aig::try_from_file(&path).unwrap_or_else(|error| {
            panic!("{name}, engine={engine:?}, preproc={preproc}: invalid proof AIGER: {error}")
        });
        let model = Aig::from_file(fixture(name));
        assert_eq!(
            proof.justice.iter().map(Vec::len).collect::<Vec<_>>(),
            model.justice.iter().map(Vec::len).collect::<Vec<_>>(),
            "{name}: certificate must preserve the model's justice shape"
        );
        assert_eq!(
            proof.fairness.len(),
            model.fairness.len(),
            "{name}: certificate must preserve the model's fairness shape"
        );
        assert!(
            proof.outputs.is_empty(),
            "{name}: unexpected output property"
        );
        // A proof must carry its invariant as a safety property, alongside rank.
        assert!(!proof.bads.is_empty(), "{name}: missing invariant");
        let (comment, symbols) = interventions(&path);
        assert_eq!(
            comment, symbols,
            "{name}: symbol table must repeat the interventions"
        );
        if let Some(checker) = external_checker() {
            let checked = check_certificate(&checker, &fixture(name), &path);
            assert!(
                checked.status.success(),
                "{name}, engine={engine:?}, preproc={preproc}: {}",
                output_text(&checked)
            );
        }
    }
}

macro_rules! proof_tests {
    ($($name:ident),+ $(,)?) => {$(
        #[test]
        fn $name() {
            assert_proved(stringify!($name));
        }
    )+};
}

proof_tests!(
    constant_false,
    transient,
    unreachable,
    multistage,
    input_transient,
    constrained_input,
    nondeterministic_init,
    generalized_transient,
    generalized_disjoint,
    fairness_transient,
    generalized_fairness,
    generalized_dead_end,
    mapping_after_coi,
    empty_justice_fairness,
    true_justice_finite_chain,
    reset_function,
);

fn assert_accepting_with_engine(name: &str, engine: &[&str]) {
    for preproc in [false, true] {
        let directory = tempfile::tempdir().unwrap();
        let certificate = directory.path().join("counterexample.cex");
        let output = run_engine(name, engine, preproc, Some(&certificate));
        assert!(
            String::from_utf8_lossy(&output.stdout).lines().last() == Some("SAT"),
            "{name}, engine={engine:?}, preproc={preproc}: {}",
            output_text(&output)
        );
        let trace = fs::read_to_string(&certificate).unwrap();
        assert!(trace.starts_with("1\nj0\n"), "{name}: {trace}");
        assert!(trace.ends_with(".\n"), "{name}: {trace}");
        let model = Aig::from_file(fixture(name));
        let lines: Vec<_> = trace.lines().collect();
        assert_eq!(lines[2].len(), model.latchs.len(), "{name}: {trace}");
        for input in &lines[3..lines.len() - 1] {
            assert_eq!(input.len(), model.inputs.len(), "{name}: {trace}");
            assert!(input.bytes().all(|c| matches!(c, b'0' | b'1' | b'x')));
        }
        if let Some(aigsim) = external_aigsim() {
            let checked = Command::new(aigsim)
                .arg("-c")
                .arg(fixture(name))
                .arg(&certificate)
                .output()
                .expect("run upstream aigsim");
            assert!(
                checked.status.success(),
                "{name}, engine={engine:?}, preproc={preproc}: {}",
                output_text(&checked)
            );
        }
    }
}

#[test]
fn accepting_runs_remain_sat() {
    for engine in ["rlive", "l2s"] {
        for name in [
            "constant_true",
            "input_accepting",
            "nondeterministic_accepting",
            "generalized_accepting",
            "empty_justice_accepting",
            "mapping_accepting",
            "constrained_generalized_accepting",
            "reset_function_accepting",
        ] {
            assert_accepting_with_engine(name, &[engine]);
        }
    }
}

#[test]
fn liveness_portfolio_preserves_certificates_and_traces() {
    for engine in [
        &["portfolio"][..],
        &["portfolio", "--config", "live_l2s"][..],
        &["portfolio", "--config", "live_rlive"][..],
        &["portfolio", "--config", "live_general"][..],
    ] {
        for name in [
            "generalized_fairness",
            "generalized_dead_end",
            "mapping_after_coi",
            "constrained_input",
            "true_justice_finite_chain",
        ] {
            assert_proved_with_engine(name, engine);
        }
        for name in ["mapping_accepting", "constrained_generalized_accepting"] {
            assert_accepting_with_engine(name, engine);
        }
    }
}

#[test]
fn liveness_engines_work_without_certificate_output() {
    for engine in ["rlive", "l2s", "portfolio"] {
        for (model, status) in [
            ("generalized_fairness", "UNSAT"),
            ("empty_justice_no_runs", "UNSAT"),
            ("empty_justice_finite_chain", "UNSAT"),
            ("mapping_accepting", "SAT"),
        ] {
            let output = run_engine(model, &[engine], true, None);
            assert!(
                String::from_utf8_lossy(&output.stdout).ends_with(&format!("\n{status}\n")),
                "{model}, {engine}: {}",
                output_text(&output)
            );
        }
    }
}

#[test]
fn vacuous_justice_unsat_proof_requires_a_rank_slot() {
    for engine in ["rlive", "l2s", "portfolio"] {
        for name in ["empty_justice_no_runs", "empty_justice_finite_chain"] {
            let directory = tempfile::tempdir().unwrap();
            let certificate = directory.path().join("unsupported.aag");
            for existing in [false, true] {
                if existing {
                    fs::write(&certificate, "existing certificate must survive\n").unwrap();
                }
                let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
                    .arg("check")
                    .arg(fixture(name))
                    .args(["--ui", "false", "--cert"])
                    .arg(&certificate)
                    .arg(engine)
                    .output()
                    .unwrap();
                assert!(
                    !output.status.success(),
                    "{engine}: {}",
                    output_text(&output)
                );
                assert!(
                    output_text(&output).contains("empty justice group without fairness"),
                    "{name}, {engine}: {}",
                    output_text(&output)
                );
                if existing {
                    assert_eq!(
                        fs::read_to_string(&certificate).unwrap(),
                        "existing certificate must survive\n"
                    );
                } else {
                    assert!(
                        !certificate.exists(),
                        "{engine}: unsupported proof was written"
                    );
                }
            }
            let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
                .arg("check")
                .arg(fixture(name))
                .args(["--ui", "false", "--cex", engine])
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{engine}: {}",
                output_text(&output)
            );
            assert!(
                String::from_utf8_lossy(&output.stdout).ends_with("\nUNSAT\n"),
                "{name}, {engine}: {}",
                output_text(&output)
            );
        }
    }
}

#[test]
fn safety_portfolio_configuration_rejects_liveness() {
    let directory = tempfile::tempdir().unwrap();
    let certificate = directory.path().join("unsupported.aag");
    let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .arg("check")
        .arg(fixture("constant_false"))
        .args(["--ui", "false", "--cert"])
        .arg(&certificate)
        .args(["portfolio", "--config", "bl_default"])
        .output()
        .unwrap();
    assert!(!output.status.success(), "{}", output_text(&output));
    assert!(
        output_text(&output).contains("cannot check liveness properties"),
        "{}",
        output_text(&output)
    );
    assert!(
        !certificate.exists(),
        "invalid portfolio emitted a certificate"
    );
}

#[test]
fn unknown_does_not_emit_a_certificate() {
    for engine in ["rlive", "l2s", "portfolio"] {
        let directory = tempfile::tempdir().unwrap();
        let certificate = directory.path().join("unknown.aag");
        let output = run_engine(
            "constant_false",
            &[engine, "--time-limit", "0"],
            false,
            Some(&certificate),
        );
        assert!(
            String::from_utf8_lossy(&output.stdout).ends_with("UNKNOWN\n"),
            "{engine}: {}",
            output_text(&output)
        );
        assert!(
            !certificate.exists(),
            "{engine}: Unknown emitted a certificate"
        );
    }
}

#[test]
fn portfolio_returns_when_its_worker_exhausts_the_bound() {
    for profile in ["live_rlive", "live_l2s"] {
        let directory = tempfile::tempdir().unwrap();
        let certificate = directory.path().join("bounded.aag");
        let start = Instant::now();
        let output = run_engine(
            "multistage",
            &[
                "portfolio",
                "--config",
                profile,
                "--end",
                "0",
                "--time-limit",
                "5",
            ],
            false,
            Some(&certificate),
        );
        assert!(
            String::from_utf8_lossy(&output.stdout).ends_with("UNKNOWN\n"),
            "{profile}: {}",
            output_text(&output)
        );
        assert!(
            start.elapsed() < Duration::from_secs(4),
            "{profile}: portfolio waited for its own timeout after the worker finished: {}",
            output_text(&output)
        );
        assert!(
            !certificate.exists(),
            "{profile}: Unknown emitted a certificate"
        );
    }
}

#[test]
fn unsupported_liveness_modes_fail_without_a_certificate() {
    for (model, engine, diagnostic) in [
        (
            "constant_false",
            "ic3",
            "liveness properties require the rlive, l2s, or general engine",
        ),
        (
            "multiple_justice_properties",
            "rlive",
            "multiple justice properties are unsupported",
        ),
        (
            "mixed_safety_liveness",
            "rlive",
            "mixed safety and liveness",
        ),
        (
            "multiple_justice_properties",
            "l2s",
            "multiple justice properties are unsupported",
        ),
        ("mixed_safety_liveness", "l2s", "mixed safety and liveness"),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let certificate = directory.path().join("unsupported.aag");
        let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
            .arg("check")
            .arg(fixture(model))
            .args(["--ui", "false", "--cert"])
            .arg(&certificate)
            .arg(engine)
            .output()
            .unwrap();
        assert!(!output.status.success(), "{}", output_text(&output));
        assert!(
            output_text(&output).contains(diagnostic),
            "{}",
            output_text(&output)
        );
        assert!(
            !certificate.exists(),
            "unsupported mode emitted a certificate"
        );
    }
}

#[test]
fn certify_option_runs_the_configured_checker() {
    let Some(checker) = external_checker() else {
        eprintln!("CERTIFAIGER is unset; skipping --certify integration");
        return;
    };
    for engine in ["rlive", "l2s", "portfolio"] {
        let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
            .arg("check")
            .arg(fixture("generalized_fairness"))
            .args(["--ui", "false", "--certify", engine, "--preproc", "true"])
            .env("CERTIFAIGER", &checker)
            .env("RUST_LOG", "info")
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", output_text(&output));
        assert!(
            String::from_utf8_lossy(&output.stdout).contains("certificate verification passed"),
            "{}",
            output_text(&output)
        );
    }
}

/// Edit only property lines, preserving symbols and intervention comments.
#[test]
fn checker_rejects_corrupted_invariant_and_rank() {
    let Some(checker) = external_checker() else {
        eprintln!("CERTIFAIGER is unset; skipping external rejection checks");
        return;
    };
    let directory = tempfile::tempdir().unwrap();
    for engine in ["rlive", "l2s"] {
        let proof_path = directory.path().join(format!("{engine}-proof.aag"));
        let output = run_engine("transient", &[engine], false, Some(&proof_path));
        assert!(
            String::from_utf8_lossy(&output.stdout).ends_with("UNSAT\n"),
            "{engine}: {}",
            output_text(&output)
        );
        let original = fs::read_to_string(&proof_path).unwrap();
        let checked = check_certificate(&checker, &fixture("transient"), &proof_path);
        assert!(checked.status.success(), "{}", output_text(&checked));
        for rank in [false, true] {
            let corrupted = directory
                .path()
                .join(if rank { "rank.aag" } else { "invariant.aag" });
            fs::write(&corrupted, corrupt_property(&original, rank)).unwrap();
            // Rejection must be semantic: the mutation remains a valid AIGER file.
            Aig::try_from_file(&corrupted).expect("mutated proof must remain valid AIGER");
            let checked = check_certificate(&checker, &fixture("transient"), &corrupted);
            assert!(
                !checked.status.success(),
                "checker accepted corrupted {}: {}",
                if rank { "rank" } else { "invariant" },
                output_text(&checked)
            );
        }
    }
}

#[test]
fn safety_certificate_with_constant_next_still_checks() {
    let directory = tempfile::tempdir().unwrap();
    let model = directory.path().join("safety.aag");
    // The latch is always false; the constant next function must survive
    // serialization in the shared safety/liveness AIGER frontend.
    fs::write(&model, "aag 1 0 1 0 0 1\n2 0\n2\n").unwrap();
    for engine in ["ic3", "portfolio"] {
        let proof = directory.path().join(format!("{engine}-safety-proof.aag"));
        let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
            .arg("check")
            .arg(&model)
            .args(["--ui", "false", "--cert"])
            .arg(&proof)
            .arg(engine)
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", output_text(&output));
        assert!(
            !String::from_utf8_lossy(&output.stderr).contains("panicked at"),
            "{}",
            output_text(&output)
        );
        assert!(
            String::from_utf8_lossy(&output.stdout).ends_with("UNSAT\n"),
            "{engine}: {}",
            output_text(&output)
        );
        let witness = Aig::from_file(&proof);
        assert!(witness.justice.is_empty());
        if let Some(checker) = external_checker() {
            let checked = check_certificate(&checker, &model, &proof);
            assert!(checked.status.success(), "{}", output_text(&checked));
        }
    }
}

#[test]
fn safety_portfolio_counterexample_still_checks() {
    let directory = tempfile::tempdir().unwrap();
    let model = directory.path().join("safety.aag");
    let certificate = directory.path().join("safety.cex");
    fs::write(&model, "aag 1 0 1 0 0 1\n2 1 0\n2\n").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .arg("check")
        .arg(&model)
        .args(["--ui", "false", "--cert"])
        .arg(&certificate)
        .arg("portfolio")
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", output_text(&output));
    assert!(
        !String::from_utf8_lossy(&output.stderr).contains("panicked at"),
        "{}",
        output_text(&output)
    );
    assert!(
        String::from_utf8_lossy(&output.stdout).lines().last() == Some("SAT"),
        "{}",
        output_text(&output)
    );
    assert!(
        fs::read_to_string(&certificate)
            .unwrap()
            .starts_with("1\nb0\n")
    );
    if let Some(aigsim) = external_aigsim() {
        let checked = Command::new(aigsim)
            .arg("-c")
            .arg(&model)
            .arg(&certificate)
            .output()
            .expect("run upstream aigsim");
        assert!(checked.status.success(), "{}", output_text(&checked));
    }
}

#[test]
fn binary_aiger_model_produces_a_checkable_certificate() {
    let directory = tempfile::tempdir().unwrap();
    let model = directory.path().join("model.aig");
    Aig::from_file(fixture("generalized_fairness")).to_file(&model, false);
    for engine in ["rlive", "l2s", "portfolio"] {
        let proof = directory.path().join(format!("{engine}-proof.aag"));
        let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
            .arg("check")
            .arg(&model)
            .args(["--ui", "false", "--cert"])
            .arg(&proof)
            .arg(engine)
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", output_text(&output));
        assert!(
            String::from_utf8_lossy(&output.stdout).ends_with("UNSAT\n"),
            "{engine}: {}",
            output_text(&output)
        );
        Aig::try_from_file(&proof).unwrap();
        if let Some(checker) = external_checker() {
            let checked = check_certificate(&checker, &model, &proof);
            assert!(checked.status.success(), "{}", output_text(&checked));
        }
    }
}
