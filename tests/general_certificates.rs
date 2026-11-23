//! The `general` engine checks all bad and justice properties together.
//! Set CERTIFAIGER to a complete checker accepting `<model> <certificate>`
//! (not the bare obligation-generating binary) to check proof semantics.
//! Set AIGSIM, or CERTIFAIGER_BIN containing aigsim, to replay SAT traces.

mod common;

use common::*;

use aig::Aig;
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

// Two safe properties with distinct cones, plus an unused original input.
const MULTIPLE_SAFE: &str = "aag 3 1 2 0 0 2\n2\n4 0 0\n6 4 0\n4\n6\n";

// Fairness can be present without justice groups; its certificate slots still
// participate in Certifaiger's liveness obligation and must be preserved.
const SAFETY_WITH_FAIRNESS: &str = "aag 2 1 1 0 0 2 0 0 3\n2\n4 5 0\n0\n0\n2\n4\n1\n";

// The first latch is always false; the second accepts only at reset.
// The justice groups deliberately have different numbers of components.
const MIXED_TRANSIENT: &str = "aag 2 0 2 0 0 2 0 2\n2 0 0\n4 0 1\n2\n0\n1\n2\n4\n4\n5\n";

// Either input value can occur infinitely often, but the shared fairness
// signal occurs only once. Both properties need that same fairness slot.
const SHARED_FAIRNESS: &str = "aag 2 1 1 0 0 0 0 2 1\n2\n4 0 1\n1\n1\n2\n3\n4\n";

// Each latch makes an independent nondeterministic choice at reset and then
// stays fixed. Neither generalized group can see both of its components.
const CONFLICTING_COMPONENTS: &str =
    "aag 3 1 2 0 0 0 0 2 1\n2\n4 4 4\n6 6 6\n2\n2\n4\n5\n6\n7\n2\n";

// An empty group still requires the global fairness signal infinitely often.
const EMPTY_WITH_FAIRNESS: &str = "aag 2 1 1 0 0 0 0 2 1\n2\n4 0 1\n0\n1\n2\n4\n";

// The constraint excludes the first bad input, the other bad latch is false,
// and an arbitrarily initialized latch becomes false after its first step.
// The second input is unused, exercising original/certificate leaf mapping.
const CONSTRAINED_NONDETERMINISTIC: &str =
    "aag 4 2 2 0 0 2 1 2 1\n2\n4\n6 0 6\n8 0 0\n2\n8\n3\n1\n2\n6\n2\n6\n1\n";

// Fairness is false, but finite safety counterexamples are still valid.
const SECOND_BAD: &str = "aag 2 1 1 0 0 2 0 1 1\n2\n4 2 0\n0\n4\n1\n0\n0\n";

// Only j1 accepts: choose the second input and the nondeterministic fixed
// latch true. Extra original input/latch positions must survive preprocessing.
const SECOND_JUSTICE: &str = "aag 4 2 2 0 0 2 0 2 1\n2\n4\n6 6 6\n8 8 0\n0\n0\n1\n2\n0\n4\n6\n1\n";

// An empty justice group is satisfiable without fairness when a loop exists.
const EMPTY_ACCEPTING: &str = "aag 0 0 0 0 0 2 0 2\n0\n0\n1\n0\n0\n";

// There are no valid runs, but j1 has no signal in which to encode a rank.
const EMPTY_NO_RUNS: &str = "aag 0 0 0 0 0 1 1 2\n0\n0\n1\n0\n0\n";

// The two-state valid path ends when the second latch becomes true.
const EMPTY_FINITE_CHAIN: &str = "aag 2 0 2 0 0 1 1 2\n2 1 0\n4 2 0\n4\n5\n1\n0\n0\n";

const INPUT_LOOP: &str = "aag 1 1 0 0 0 0 0 2\n2\n1\n1\n0\n2\n";

const MULTISTAGE: &str = "aag 3 0 3 0 0 0 0 2\n2 4 1\n4 6 1\n6 0 1\n2\n1\n2\n4\n6\n";

fn write_model(directory: &Path, contents: &str) -> PathBuf {
    let path = directory.join("model.aag");
    fs::write(&path, contents).unwrap();
    Aig::try_from_file(&path).expect("test model must be valid AIGER");
    path
}

fn run_engine(
    model: &Path,
    certificate: Option<&Path>,
    engine: &str,
    preproc: bool,
    options: &[&str],
) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_ric3"));
    command
        .arg("check")
        .arg(model)
        .args(["--ui", "false"])
        .env("RUST_LOG", "info");
    if let Some(certificate) = certificate {
        command.arg("--cert").arg(certificate);
    }
    command
        .arg(engine)
        .args(["--preproc", if preproc { "true" } else { "false" }])
        .args(options)
        .output()
        .expect("run rIC3 general engine")
}

fn assert_status(output: &Output, expected: &str) {
    assert!(output.status.success(), "{}", output_text(output));
    assert!(
        !String::from_utf8_lossy(&output.stderr).contains("panicked at"),
        "{}",
        output_text(output)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).lines().last(),
        Some(expected),
        "{}",
        output_text(output)
    );
}

fn assert_proof(model: &Path, certificate: &Path) {
    let original = Aig::from_file(model);
    let proof = Aig::try_from_file(certificate).expect("proof must be valid AIGER");
    assert_eq!(
        proof.justice.iter().map(Vec::len).collect::<Vec<_>>(),
        original.justice.iter().map(Vec::len).collect::<Vec<_>>(),
        "certificate must preserve every original justice group and its size"
    );
    assert_eq!(
        proof.fairness.len(),
        original.fairness.len(),
        "certificate must preserve the original global fairness slots"
    );
    assert!(proof.outputs.is_empty(), "unexpected output property");
    assert!(
        !proof.bads.is_empty(),
        "certificate is missing its invariant"
    );
    if let Some(checker) = external_checker() {
        let checked = check_certificate(&checker, model, certificate);
        assert!(checked.status.success(), "{}", output_text(&checked));
    }
}

fn assert_proved(contents: &str) {
    let directory = tempfile::tempdir().unwrap();
    let model = write_model(directory.path(), contents);
    for preproc in [false, true] {
        let certificate = directory.path().join(format!("proof-{preproc}.aag"));
        let output = run_engine(&model, Some(&certificate), "general", preproc, &[]);
        assert_status(&output, "UNSAT");
        assert_proof(&model, &certificate);
    }
}

#[test]
fn all_safety_properties_are_proved() {
    assert_proved(MULTIPLE_SAFE);
}

#[test]
fn safety_only_certificate_preserves_global_fairness_slots() {
    assert_proved(SAFETY_WITH_FAIRNESS);
}

#[test]
fn mixed_safety_and_differently_sized_justice_groups_are_proved() {
    assert_proved(MIXED_TRANSIENT);
}

#[test]
fn justice_groups_share_global_fairness() {
    assert_proved(SHARED_FAIRNESS);
}

#[test]
fn each_generalized_group_requires_all_its_components() {
    assert_proved(CONFLICTING_COMPONENTS);
}

#[test]
fn empty_group_uses_global_fairness() {
    assert_proved(EMPTY_WITH_FAIRNESS);
}

#[test]
fn constraints_and_nondeterministic_initialization_survive_certification() {
    assert_proved(CONSTRAINED_NONDETERMINISTIC);
}

fn assert_accepting(contents: &str, property: &str, engine: &str) {
    let directory = tempfile::tempdir().unwrap();
    let model = write_model(directory.path(), contents);
    let original = Aig::from_file(&model);
    for preproc in [false, true] {
        let certificate = directory.path().join(format!("trace-{preproc}.cex"));
        let output = run_engine(&model, Some(&certificate), engine, preproc, &[]);
        assert_status(&output, "SAT");
        let trace = fs::read_to_string(&certificate).unwrap();
        assert!(trace.starts_with(&format!("1\n{property}\n")), "{trace}");
        assert!(trace.ends_with(".\n"), "{trace}");
        let lines: Vec<_> = trace.lines().collect();
        assert!(lines.len() >= 4, "{trace}");
        assert_eq!(lines[2].len(), original.latchs.len(), "{trace}");
        for input in &lines[3..lines.len() - 1] {
            assert_eq!(input.len(), original.inputs.len(), "{trace}");
            assert!(input.bytes().all(|c| matches!(c, b'0' | b'1' | b'x')));
        }
        if let Some(aigsim) = external_aigsim() {
            let checked = Command::new(aigsim)
                .arg("-c")
                .arg(&model)
                .arg(&certificate)
                .output()
                .expect("replay trace with upstream aigsim");
            assert!(checked.status.success(), "{}", output_text(&checked));
        }
    }
}

#[test]
fn safety_counterexample_identifies_b1_even_with_impossible_fairness() {
    assert_accepting(SECOND_BAD, "b1", "general");
}

#[test]
fn generalized_counterexample_identifies_j1_and_original_trace_shape() {
    assert_accepting(SECOND_JUSTICE, "j1", "general");
}

#[test]
fn empty_group_without_fairness_can_still_produce_a_sat_trace() {
    assert_accepting(EMPTY_ACCEPTING, "j1", "general");
}

#[test]
fn single_frame_input_loop_produces_a_replayable_j1_trace() {
    assert_accepting(INPUT_LOOP, "j1", "general");
}

#[test]
fn multi_signal_alias_supports_proofs_and_counterexamples() {
    let directory = tempfile::tempdir().unwrap();
    let model = write_model(directory.path(), MIXED_TRANSIENT);
    let certificate = directory.path().join("proof.aag");
    let output = run_engine(&model, Some(&certificate), "multi-signal", true, &[]);
    assert_status(&output, "UNSAT");
    assert_proof(&model, &certificate);
    assert_accepting(SECOND_JUSTICE, "j1", "multi-signal");
}

#[test]
fn binary_aiger_mixed_model_produces_a_checkable_certificate() {
    let directory = tempfile::tempdir().unwrap();
    let ascii = write_model(directory.path(), CONSTRAINED_NONDETERMINISTIC);
    let binary = directory.path().join("model.aig");
    Aig::from_file(ascii).to_file(&binary, false);
    let certificate = directory.path().join("proof.aag");
    let output = run_engine(&binary, Some(&certificate), "general", true, &[]);
    assert_status(&output, "UNSAT");
    assert_proof(&binary, &certificate);
}

/// The justice signal holds once, one step after a 24-bit counter first
/// reaches its maximum: budget 1 proves at once, while budget 0's spurious
/// counterexample lies 2^24 steps deep.
fn late_single_acceptance() -> String {
    const BITS: usize = 24;
    let counter: Vec<usize> = (1..=BITS).map(|v| 2 * v).collect();
    let (seen, maximum) = (2 * BITS + 2, 2 * BITS + 4);
    let mut ands = String::new();
    let mut gates = 0;
    let mut and = |a: usize, b: usize| {
        gates += 1;
        let lit = maximum + 2 * gates;
        ands += &format!("{lit} {a} {b}\n");
        lit
    };
    let mut latches = format!("{} {}\n", counter[0], counter[0] ^ 1);
    let mut carry = counter[0];
    for &bit in &counter[1..] {
        let both = and(bit, carry);
        let neither = and(bit ^ 1, carry ^ 1);
        latches += &format!("{bit} {}\n", and(both ^ 1, neither ^ 1));
        carry = both;
    }
    let seen_next = and(seen ^ 1, maximum ^ 1) ^ 1;
    let justice = and(maximum, seen ^ 1);
    latches += &format!("{seen} {seen_next}\n{maximum} {carry}\n");
    format!(
        "aag {} 0 {} 0 {gates} 0 0 1\n{latches}1\n{justice}\n{ands}",
        maximum / 2 + gates,
        BITS + 2
    )
}

#[test]
fn larger_budget_proves_while_a_smaller_one_runs() {
    let directory = tempfile::tempdir().unwrap();
    let model = write_model(directory.path(), &late_single_acceptance());
    let options = ["--workers", "1", "--time-limit", "2"];
    let output = run_engine(&model, None, "general", true, &options);
    assert_status(&output, "UNKNOWN");
    let certificate = directory.path().join("proof.aag");
    let output = run_engine(
        &model,
        Some(&certificate),
        "general",
        true,
        &["--workers", "2"],
    );
    assert_status(&output, "UNSAT");
    assert_proof(&model, &certificate);
}

#[test]
fn zero_budget_returns_unknown_without_overwriting_a_certificate() {
    let directory = tempfile::tempdir().unwrap();
    let model = write_model(directory.path(), MULTISTAGE);
    let certificate = directory.path().join("unknown.aag");
    for existing in [false, true] {
        if existing {
            fs::write(&certificate, "existing certificate must survive\n").unwrap();
        }
        let output = run_engine(
            &model,
            Some(&certificate),
            "general",
            false,
            &["--max-budget", "0"],
        );
        assert_status(&output, "UNKNOWN");
        if existing {
            assert_eq!(
                fs::read_to_string(&certificate).unwrap(),
                "existing certificate must survive\n"
            );
        } else {
            assert!(!certificate.exists(), "UNKNOWN emitted a certificate");
        }
    }
}

#[test]
fn zero_time_limit_returns_unknown_without_a_certificate() {
    let directory = tempfile::tempdir().unwrap();
    let model = write_model(directory.path(), MULTISTAGE);
    let certificate = directory.path().join("unknown.aag");
    let output = run_engine(
        &model,
        Some(&certificate),
        "general",
        false,
        &["--time-limit", "0"],
    );
    assert_status(&output, "UNKNOWN");
    assert!(!certificate.exists(), "UNKNOWN emitted a certificate");
}

fn assert_unrepresentable_empty_group(contents: &str) {
    let directory = tempfile::tempdir().unwrap();
    let model = write_model(directory.path(), contents);
    for preproc in [false, true] {
        let output = run_engine(&model, None, "general", preproc, &[]);
        assert_status(&output, "UNSAT");
        let certificate = directory.path().join(format!("unsupported-{preproc}.aag"));
        for existing in [false, true] {
            if existing {
                fs::write(&certificate, "existing certificate must survive\n").unwrap();
            }
            let output = run_engine(&model, Some(&certificate), "general", preproc, &[]);
            assert!(!output.status.success(), "{}", output_text(&output));
            assert!(
                output_text(&output).contains("empty justice group without fairness"),
                "{}",
                output_text(&output)
            );
            if existing {
                assert_eq!(
                    fs::read_to_string(&certificate).unwrap(),
                    "existing certificate must survive\n"
                );
            } else {
                assert!(!certificate.exists(), "unsupported proof was written");
            }
        }
    }
}

#[test]
fn empty_group_without_fairness_reports_unrepresentable_unsat_proof() {
    assert_unrepresentable_empty_group(EMPTY_NO_RUNS);
    assert_unrepresentable_empty_group(EMPTY_FINITE_CHAIN);
}

/// Preserve variable identities, symbols, and intervention comments while
/// altering only the proof's invariant or progress-relation property slots.
#[test]
fn checker_rejects_corrupted_mixed_invariant_and_ranks() {
    let Some(checker) = external_checker() else {
        eprintln!("CERTIFAIGER is unset; skipping external rejection checks");
        return;
    };
    let directory = tempfile::tempdir().unwrap();
    let model = write_model(directory.path(), MIXED_TRANSIENT);
    let certificate = directory.path().join("proof.aag");
    let output = run_engine(&model, Some(&certificate), "general", false, &[]);
    assert_status(&output, "UNSAT");
    let checked = check_certificate(&checker, &model, &certificate);
    assert!(checked.status.success(), "{}", output_text(&checked));
    let original = fs::read_to_string(&certificate).unwrap();
    for rank in [false, true] {
        let corrupted = directory
            .path()
            .join(if rank { "rank.aag" } else { "invariant.aag" });
        fs::write(&corrupted, corrupt_property(&original, rank)).unwrap();
        Aig::try_from_file(&corrupted).expect("mutation must remain valid AIGER");
        let checked = check_certificate(&checker, &model, &corrupted);
        assert!(
            !checked.status.success(),
            "checker accepted corrupted {}: {}",
            if rank { "rank" } else { "invariant" },
            output_text(&checked)
        );
    }
}

#[test]
fn certify_option_checks_a_mixed_multi_signal_certificate() {
    let Some(checker) = external_checker() else {
        eprintln!("CERTIFAIGER is unset; skipping --certify integration");
        return;
    };
    let directory = tempfile::tempdir().unwrap();
    let model = write_model(directory.path(), MIXED_TRANSIENT);
    let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .arg("check")
        .arg(model)
        .args(["--ui", "false", "--certify", "general", "--preproc", "true"])
        .env("CERTIFAIGER", checker)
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
