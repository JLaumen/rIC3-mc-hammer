//! Helpers shared by the integration tests.
// Each test crate uses only some of them.
#![allow(dead_code)]

use aig::Aig;
use logicrs::Lit;
use std::{
    ffi::OsString,
    path::{Path, PathBuf},
    process::{Command, Output},
};

/// A bad property on the counter's value.
pub enum Bad {
    Eq(u64),
    Gt(u64),
}

/// ASCII AIGER of a `width`-bit counter from zero that counts up to `limit` and stays there, or
/// wraps around without a limit, with one bad property per entry of `bads`.
pub fn counter(width: usize, limit: Option<u64>, bads: &[Bad]) -> String {
    let mut aig = Aig::new();
    let bits: Vec<Lit> = (0..width).map(|_| aig.new_leaf_node().lit()).collect();
    let mut carry = Lit::constant(true);
    let mut next = Vec::new();
    for &b in &bits {
        next.push(!aig.new_eq_node(b, carry));
        carry = aig.new_and_node(b, carry);
    }
    if let Some(limit) = limit {
        let below = !gt(&mut aig, &bits, limit - 1);
        for (n, &b) in next.iter_mut().zip(&bits) {
            let (count, stay) = (aig.new_and_node(below, *n), aig.new_and_node(!below, b));
            *n = aig.new_or_node(count, stay);
        }
    }
    for (b, n) in bits.iter().zip(next) {
        aig.add_latch(b.var(), n, Some(Lit::constant(false)));
    }
    for bad in bads {
        let lit = match *bad {
            Bad::Eq(k) => eq(&mut aig, &bits, k),
            Bad::Gt(k) => gt(&mut aig, &bits, k),
        };
        aig.bads.push(lit);
    }
    let mut out = Vec::new();
    aig.write_aiger(&mut out, true).unwrap();
    String::from_utf8(out).unwrap()
}

/// `bits == k`, least significant bit first.
fn eq(aig: &mut Aig, bits: &[Lit], k: u64) -> Lit {
    assert!(k < 1 << bits.len());
    aig.new_ands_node(
        bits.iter()
            .enumerate()
            .map(|(i, &b)| b.not_if(k >> i & 1 == 0)),
    )
}

/// `bits > k` as unsigned numbers, least significant bit first.
fn gt(aig: &mut Aig, bits: &[Lit], k: u64) -> Lit {
    assert!(k < 1 << bits.len());
    let mut gt = Lit::constant(false);
    for (i, &b) in bits.iter().enumerate() {
        gt = if k >> i & 1 == 1 {
            aig.new_and_node(b, gt)
        } else {
            aig.new_or_node(b, gt)
        };
    }
    gt
}

pub fn output_text(output: &Output) -> String {
    format!(
        "status: {}\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

/// The complete checker named by `CERTIFAIGER`, if any.
pub fn external_checker() -> Option<OsString> {
    std::env::var_os("CERTIFAIGER").filter(|path| !path.is_empty())
}

/// The AIGER simulator named by `AIGSIM`, or the `aigsim` in `CERTIFAIGER_BIN`.
pub fn external_aigsim() -> Option<PathBuf> {
    std::env::var_os("AIGSIM").map(PathBuf::from).or_else(|| {
        std::env::var_os("CERTIFAIGER_BIN")
            .map(|directory| PathBuf::from(directory).join("aigsim"))
            .filter(|path| path.is_file())
    })
}

pub fn check_certificate(checker: &OsString, model: &Path, certificate: &Path) -> Output {
    Command::new(checker)
        .arg(model)
        .arg(certificate)
        .output()
        .expect("run the checker named by CERTIFAIGER")
}

/// The certificate with its ranking literals (`rank`) or its invariant made constant true.
pub fn corrupt_property(certificate: &str, rank: bool) -> String {
    let mut lines: Vec<_> = certificate.lines().map(str::to_owned).collect();
    let mut header = lines[0].split_whitespace();
    assert_eq!(header.next(), Some("aag"));
    let mut counts: Vec<usize> = header.map(|n| n.parse().unwrap()).collect();
    counts.resize(9, 0);
    let bad_start = 1 + counts[1] + counts[2] + counts[3];
    let slots = if rank {
        let sizes_start = bad_start + counts[5] + counts[6];
        let justice_literals: usize = lines[sizes_start..sizes_start + counts[7]]
            .iter()
            .map(|n| n.parse::<usize>().unwrap())
            .sum();
        let rank_start = sizes_start + counts[7];
        rank_start..rank_start + justice_literals + counts[8]
    } else {
        bad_start..bad_start + counts[5]
    };
    assert!(!slots.is_empty());
    for literal in &mut lines[slots] {
        *literal = "1".to_owned();
    }
    lines.join("\n") + "\n"
}
