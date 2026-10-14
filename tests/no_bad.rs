use aig::Aig;
use logicrs::Lit;
use rIC3::frontend::{Frontend, aig::AigFrontend};
use std::{io::Write, process::Command};

// Issue #194: a valid model need not declare any bad properties.
const NO_BAD: &str = "aag 1 0 1 0 0
2 2 2
";

// Inputs and constraints do not introduce a safety property (outputs would: without bad
// properties, rIC3 checks the outputs of an AIGER model).
const NO_BAD_WITH_CONSTRAINT: &str = "aag 5 1 1 0 3 0 1
2
4 11
2
6 2 5
8 3 4
10 7 9
i0 enable
l0 state
";

fn aag_model(content: &str) -> tempfile::NamedTempFile {
    let mut model = tempfile::Builder::new().suffix(".aag").tempfile().unwrap();
    model.write_all(content.as_bytes()).unwrap();
    model
}

fn run_cli(content: &str, args: &[&str]) -> String {
    let model = aag_model(content);
    let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .arg("check")
        .arg(model.path())
        .args(["--ui", "false"])
        .args(args)
        .env("RUST_LOG", "off")
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(
        output.status.success(),
        "args={args:?}, status={}\n{stdout}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    stdout
}

fn check_no_bad(engine: &str) {
    for model in [NO_BAD, NO_BAD_WITH_CONSTRAINT] {
        for preproc in [true, false] {
            for cex in [true, false] {
                let mut args = Vec::new();
                if cex {
                    args.push("--cex");
                }
                // BMC cannot prove safety; bound its search for the false bad.
                args.extend([engine, "--end", "2"]);
                if !preproc {
                    args.extend(["--preproc", "false"]);
                }
                let stdout = run_cli(model, &args);
                let expected = match engine {
                    "bmc" => "UNKNOWN(p0)\nUNKNOWN\n",
                    _ => "UNSAT(p0)\nUNSAT\n",
                };
                assert_eq!(stdout, expected, "args={args:?}");
            }
        }
    }
}

#[test]
fn ic3_accepts_models_without_bad_properties() {
    check_no_bad("ic3");
}

#[test]
fn kind_accepts_models_without_bad_properties() {
    check_no_bad("kind");
}

#[test]
fn bmc_accepts_models_without_bad_properties() {
    check_no_bad("bmc");
}

#[test]
fn frontend_adds_false_bad() {
    for content in [NO_BAD, NO_BAD_WITH_CONSTRAINT] {
        let model = aag_model(content);
        let (ts, _) = AigFrontend::new(Aig::from_file(model.path())).ts();
        assert_eq!(ts.bad.as_slice(), &[Lit::FALSE]);
    }
}

#[test]
fn no_bad_writes_a_proof() {
    for engine in ["ic3", "kind"] {
        let dir = tempfile::tempdir().unwrap();
        let cert = dir.path().join("safe.aag");
        let stdout = run_cli(
            NO_BAD_WITH_CONSTRAINT,
            &["--cert", cert.to_str().unwrap(), engine, "--end", "2"],
        );
        assert_eq!(stdout, "UNSAT(p0)\nUNSAT\n");
        let proof = Aig::from_file(&cert);
        assert_eq!(proof.bads.len(), 1);
        let stdout = run_cli(
            &std::fs::read_to_string(&cert).unwrap(),
            &["ic3", "--end", "5"],
        );
        assert_eq!(stdout, "UNSAT(p0)\nUNSAT\n");
    }
}
