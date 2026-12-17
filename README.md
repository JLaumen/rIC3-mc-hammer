# rIC3-mc-hammer

[![CI](https://github.com/JLaumen/rIC3-mc-hammer/actions/workflows/ci.yml/badge.svg)](https://github.com/JLaumen/rIC3-mc-hammer/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/License-BSD_3--Clause-blue.svg)](https://opensource.org/licenses/BSD-3-Clause)

A certifying hardware model checker for safety and liveness properties of AIGER circuits. It is
the [rIC3](https://github.com/gipsyh/rIC3) model checker (upstream commit `7d3c937`) with
certifying liveness engines added, and the model checker that the Lean model checker mc-hammer
calls. Every proof comes with a witness circuit in the format of
[Certifaiger](https://github.com/Froleyks/certifaiger), every violation with an AIGER trace.

Compared with upstream rIC3, version 1.0.0

- adds the liveness engines `l2s` and `general` and a liveness portfolio, and makes these and
  upstream's `rlive` write Certifaiger witnesses;
- checks several safety and justice properties together (`general`);
- writes witnesses over the model's own inputs, latches, and gates, with `MAPPING` and
  `INTERVENTION` comments that the symbol table repeats;
- reads AIGER reset functions (latches reset to any literal);
- prints the verdict on all checked properties as the last line;
- leaves out BTOR2 and the word-level engines, the engine `multi-prop` (it writes no
  certificates), the RTL flow (`ric3 run`, Yosys), and CIll.

## Install

Linux and macOS, with Rust (stable), Clang (or `CC` and `CXX` naming another C and C++ compiler),
CMake, and Make:

```sh
git clone --recurse-submodules https://github.com/JLaumen/rIC3-mc-hammer
cd rIC3-mc-hammer
cargo build --release      # target/release/ric3
cargo install --path .     # optional: ric3 on PATH
```

## Usage

```sh
ric3 check model.aig portfolio                     # engines in parallel, first answer wins
ric3 check model.aig --cert witness.aag portfolio  # also write the witness or the trace
ric3 check model.aig --ui false general            # no terminal UI, as for scripts
```

Options of `check` come before the engine, the engine's options after it (`ric3 check --help`,
`ric3 check model.aig ic3 --help`). `--cert PATH` writes the witness of a proof or the trace of a
violation, `--cex` prints the trace, and `--certify` checks the certificate (see below). Models
are `.aig` or `.aag` files, with bad properties (outputs if there are none), justice properties,
fairness constraints, and invariant constraints.

| Engine | Properties |
| --- | --- |
| `portfolio` | safety; or one justice property, through `rlive`, `l2s`, and `general` |
| `ic3`, `kind`, `bmc` | safety |
| `rlive`, `l2s` | one justice property, with fairness |
| `general` | any number of bad and justice properties, with fairness |

A model with several justice properties, or with both bad and justice properties, needs `general`.

**Output.** The last line of standard output is the verdict on all checked properties: `UNSAT`
(all hold), `SAT` (one is violated), or `UNKNOWN`. Before it, a line `UNSAT(pN)`, `SAT(pN)`, or
`UNKNOWN(pN)` gives the result of property `N` when it is checked alone: the model's only
property, or the one `--prop` selects. Otherwise the properties are checked together, as one;
`general` always checks them so. A trace names the violated property: `bN` for bad property `N`,
`jN` for justice property `N`.

## Certificates

A witness (for `UNSAT`) is an ASCII AIGER circuit that Certifaiger 10.3.1 checks against the
model; Certifaiger 10.4 changed one of the liveness obligations.
`scripts/check-liveness-certificate.py` runs Certifaiger and its SAT checks on a witness, or
AIGER's `aigsim` on a trace, and succeeds only if the certificate is valid. `--certify` runs it
when `CERTIFAIGER` names it:

```sh
git clone https://github.com/Froleyks/certifaiger ../certifaiger
git -C ../certifaiger checkout 29d6d3fe4cbac4b9fb6535326c8caf01ff2bd1a4
make -C ../certifaiger     # static build: needs the static C library
export CERTIFAIGER="$PWD/scripts/check-liveness-certificate.py"
export CERTIFAIGER_BIN="$PWD/../certifaiger/bin"
ric3 check model.aig --cert witness.aag --certify portfolio
```

[Liveness certificates](docs/liveness-certificates.md) describes the witnesses of `rlive` and `l2s`
and the supported models, [multiple signals](docs/multiple-signals.md) the `general` engine, and
[L2S proof construction](docs/l2s-proof.md) the proof behind `l2s`'s witnesses.

## Development

```sh
cargo fmt --all --check
cargo test --release --workspace      # with CERTIFAIGER set, also checks every certificate
python3 tests/fuzz_liveness.py --ric3 target/release/ric3 --engine general --cases 100
```

`tests/fuzz_liveness.py` checks a liveness engine (`--engine rlive`, `l2s`, `general`, or
`portfolio`) on random models against an explicit-state oracle, and checks every certificate; it
needs `CERTIFAIGER_BIN`. CI runs the format check, the tests, and the fuzzer on all four with
Certifaiger 10.3.1.

The additions to upstream rIC3 are the engines `src/l2s.rs` and `src/general.rs`; the witnesses of
`rlive` (`src/rlive/`), of all engines (`src/transys/certify.rs`), and their AIGER form
(`src/frontend/aig/`); the output in `src/cli/check.rs`; the reset functions in
`deps/aig-rs/src/aiger.rs`; and the tests `tests/liveness_certificates.rs`,
`tests/general_certificates.rs`, and `tests/fuzz_liveness.py`.

## Credits

rIC3 is by Yuheng Su; see [The rIC3 Hardware Model Checker](https://doi.org/10.1007/978-3-031-98668-0_9)
(CAV 2025). The liveness certificates follow the proof loggers of
[Voiraig](https://github.com/Froleyks/voiraig) by Nils Froleyks and Emily Yu. The liveness engines
and certificates of rIC3-mc-hammer were added by Emily Yu, Nils Froleyks, and Jasper Laumen.

Copyright (C) 2023 - Present, Yuheng Su (gipsyh.icu@gmail.com). Distributed under the BSD 3-Clause
License; `src/general.rs` contains portions of Voiraig under the MIT License.
