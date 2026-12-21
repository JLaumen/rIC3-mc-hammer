# rIC3-mc-hammer

[![CI](https://github.com/JLaumen/rIC3-mc-hammer/actions/workflows/ci.yml/badge.svg)](https://github.com/JLaumen/rIC3-mc-hammer/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/License-BSD_3--Clause-blue.svg)](LICENSE)

`rIC3-mc-hammer` checks safety and liveness properties of hardware circuits in the [AIGER](https://fmv.jku.at/aiger/) format. Its answers come with a certificate that you can check independently:

- If the properties hold (`UNSAT`), a [Certifaiger](https://github.com/Froleyks/certifaiger) witness circuit.
- If a property is violated (`SAT`), a counterexample trace.

It is a fork of [rIC3](https://github.com/gipsyh/rIC3) and the solver behind [mc-hammer](https://github.com/JLaumen/mc-hammer), which checks the certificates in Lean 4. If you use mc-hammer, `lake build` installs `ric3` for you.

## Install

On Linux x86_64:

```sh
curl -sSfLO https://github.com/JLaumen/rIC3-mc-hammer/releases/download/v1.0.0/ric3-mc-hammer-1.0.0-x86_64-linux.tar.gz
curl -sSfLO https://github.com/JLaumen/rIC3-mc-hammer/releases/download/v1.0.0/SHA256SUMS
sha256sum --ignore-missing -c SHA256SUMS
tar -xzf ric3-mc-hammer-1.0.0-x86_64-linux.tar.gz
./ric3-mc-hammer-1.0.0-x86_64-linux/ric3 --version
```

The [Releases](https://github.com/JLaumen/rIC3-mc-hammer/releases) page also has binaries for Linux aarch64 and for macOS on Apple Silicon and Intel. The Linux binaries need glibc 2.34 or newer.

To build from source on Linux or macOS, you need Rust 1.89 or newer, Clang or another C/C++ compiler (set `CC` and `CXX`), CMake, and Make:

```sh
git clone --recurse-submodules https://github.com/JLaumen/rIC3-mc-hammer
cd rIC3-mc-hammer
cargo install --path . --locked
```

## Use

```sh
ric3 check model.aig portfolio                     # check the model
ric3 check model.aig --cert witness.aag portfolio  # also write the certificate
ric3 check model.aig --ui false portfolio          # no terminal UI, for scripts
```

Models can be binary (`.aig`) or ASCII (`.aag`). Options of `check` go before the engine name, and options of the engine go after it. `ric3 check --help` and `ric3 check model.aig portfolio --help` list them.

### Choose an engine

Use `portfolio`, which runs several engines in parallel. Use `general` if the model has several justice properties, or both bad-state and justice properties.

| Engine | Properties it checks |
| --- | --- |
| `portfolio` | Bad-state properties, or one justice property |
| `general` | Any combination of bad-state and justice properties |
| `ic3`, `kind`, `bmc` | Bad-state properties |
| `rlive`, `l2s` | One justice property |

All engines support invariant constraints, and those for justice properties also support fairness constraints. In a model without bad-state or justice properties, the outputs are the bad-state properties.

### Read the result

The last line of the output is the verdict on all checked properties:

| Verdict | Meaning |
| --- | --- |
| `UNSAT` | All properties hold |
| `SAT` | At least one property is violated |
| `UNKNOWN` | Undecided, for example because of a time limit |

When a single property is checked, an earlier line gives its result by index, such as `UNSAT(p0)`. A counterexample trace names the violated property: `b0` is the first bad-state property and `j0` the first justice property.

### Check the certificate

`scripts/check-liveness-certificate.py` checks both witness circuits and traces. [Checking certificates](docs/certificates.md) explains how to set it up, and which models need preparation first.

How the witness circuits are built, and why they are valid, is described in [Witness constructions](docs/constructions.md).

## Develop

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --release --workspace --locked
python3 tests/fuzz_liveness.py --ric3 target/release/ric3 --engine portfolio --cases 50
```

The tests check certificates only if `CERTIFAIGER` is set, and the fuzzer needs `CERTIFAIGER_BIN`; see [Checking certificates](docs/certificates.md#check-from-ric3). CI runs all of this, and fuzzes `rlive`, `l2s`, `general`, and `portfolio`.

## Credits and license

rIC3 was created by Yuheng Su; see *The rIC3 Hardware Model Checker* ([CAV 2025](https://doi.org/10.1007/978-3-031-98668-0_9)). This fork starts from commit `7d3c937` and adds certificates for liveness, the `l2s` and `general` engines, and support for reset functions. It removes what certified AIGER checking does not need, such as BTOR2 and word-level engines, the RTL flow (`ric3 run`), and CIll.

The liveness proof constructions build on [Voiraig](https://github.com/Froleyks/voiraig) by Nils Froleyks and Emily Yu. The certifying liveness engines, multi-signal backend, and mc-hammer integration were developed by Emily Yu, Nils Froleyks, and Jasper Laumen.

Copyright (C) 2023–Present, Yuheng Su (`gipsyh.icu@gmail.com`). Distributed under the [BSD 3-Clause License](LICENSE); `src/general.rs` incorporates portions of Voiraig under the MIT License.
