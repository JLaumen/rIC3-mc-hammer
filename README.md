# rIC3-mc-hammer

[![CI](https://github.com/JLaumen/rIC3-mc-hammer/actions/workflows/ci.yml/badge.svg)](https://github.com/JLaumen/rIC3-mc-hammer/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/License-BSD_3--Clause-blue.svg)](https://opensource.org/licenses/BSD-3-Clause)

**A certifying hardware model checker for safety and liveness.** rIC3-mc-hammer checks AIGER circuits and backs every answer with a certificate you can check independently: a [Certifaiger](https://github.com/Froleyks/certifaiger) witness circuit when the properties hold, an AIGER trace when one fails.

It is a fork of the [rIC3](https://github.com/gipsyh/rIC3) model checker that adds certifying liveness engines, and it is the model checker behind [mc-hammer](https://github.com/JLaumen/mc-hammer), which turns its answers into Lean proofs.

## Features

- **Safety and liveness** of AIGER circuits: bad-state properties, justice properties, fairness constraints, and invariant constraints.
- **Certificates for everything**: Certifaiger witnesses for proofs, including liveness proofs (`rlive`, `l2s`, `general`), and AIGER traces for counterexamples.
- **Several properties at once**: the `general` engine checks any number of safety and justice properties together.
- **A portfolio** that runs engines in parallel and returns the first answer.
- **Readable witnesses**: they are built over the model's own inputs, latches, and gates.

## Installation

Prebuilt `ric3` binaries for Linux x86_64 are attached to each [release](https://github.com/JLaumen/rIC3-mc-hammer/releases).

To build from source on Linux or macOS, with Rust (stable), Clang, CMake, and Make (set `CC` and `CXX` to use another C and C++ compiler):

```sh
git clone --recurse-submodules https://github.com/JLaumen/rIC3-mc-hammer
cd rIC3-mc-hammer
cargo install --path .     # installs ric3 on your PATH
```

`cargo build --release` builds `target/release/ric3` without installing it.

## Usage

```sh
ric3 check model.aig portfolio                       # check with all suitable engines in parallel
ric3 check model.aig --cert witness.aag portfolio    # also write the certificate
ric3 check model.aig --cex portfolio                 # print the counterexample trace
ric3 check model.aig --ui false general              # plain output, for scripts
```

Models are `.aig` or `.aag` files. If a model has no bad properties, its outputs are used instead. Options of `check` go before the engine name, the engine's own options after it; `ric3 check --help` and `ric3 check model.aig ic3 --help` list them.

### Engines

| Engine | Checks |
| --- | --- |
| `portfolio` | safety, or a single justice property (runs `rlive`, `l2s`, and `general`) |
| `ic3`, `kind`, `bmc` | safety |
| `rlive`, `l2s` | a single justice property, with fairness |
| `general` | any number of bad and justice properties, with fairness |

Use `general` for a model with several justice properties, or with both bad and justice properties.

### Output

The last line of standard output is the verdict on all checked properties:

| Verdict | Meaning |
| --- | --- |
| `UNSAT` | all properties hold |
| `SAT` | a property is violated |
| `UNKNOWN` | no answer |

When a single property is checked (the model's only property, or the one selected with `--prop N`), a line `UNSAT(pN)`, `SAT(pN)`, or `UNKNOWN(pN)` before it gives its result. Otherwise the properties are checked together, as one. A trace names the violated property: `bN` for bad property `N`, `jN` for justice property `N`.

## Checking certificates

A witness is an ASCII AIGER circuit that Certifaiger 10.3.1 checks against the model (Certifaiger 10.4 changed one of the liveness checks). The script `scripts/check-liveness-certificate.py` checks a witness with Certifaiger, or a trace with AIGER's `aigsim`, and succeeds only if the certificate is valid. To have `ric3` check its own certificates, build Certifaiger and pass `--certify`:

```sh
git clone https://github.com/Froleyks/certifaiger ../certifaiger
git -C ../certifaiger checkout 29d6d3fe4cbac4b9fb6535326c8caf01ff2bd1a4
make -C ../certifaiger     # static build: needs the static C library

export CERTIFAIGER="$PWD/scripts/check-liveness-certificate.py"
export CERTIFAIGER_BIN="$PWD/../certifaiger/bin"
ric3 check model.aig --cert witness.aag --certify portfolio
```

## Documentation

- [Liveness certificates](docs/liveness-certificates.md): the witnesses of `rlive` and `l2s`, and the supported models.
- [Multiple signals](docs/multiple-signals.md): the `general` engine.
- [L2S proof construction](docs/l2s-proof.md): the proof behind the witnesses of `l2s`.

## Differences from upstream rIC3

rIC3-mc-hammer is based on upstream commit `7d3c937`. Compared with upstream, it

- adds the liveness engines `l2s` and `general` and a liveness portfolio, and makes these and upstream's `rlive` write Certifaiger witnesses;
- checks several safety and justice properties together (`general`);
- writes witnesses over the model's own inputs, latches, and gates, with `MAPPING` and `INTERVENTION` comments repeated in the symbol table;
- reads AIGER reset functions (latches that reset to any literal);
- prints the verdict on all checked properties as the last line;
- leaves out BTOR2 and the word-level engines, the `multi-prop` engine (it writes no certificates), the RTL flow (`ric3 run`, Yosys), and CIll.

## Credits

rIC3 is by Yuheng Su; see [The rIC3 Hardware Model Checker](https://doi.org/10.1007/978-3-031-98668-0_9) (CAV 2025). The liveness certificates follow the proof loggers of [Voiraig](https://github.com/Froleyks/voiraig) by Nils Froleyks and Emily Yu. The liveness engines and certificates of rIC3-mc-hammer were added by Emily Yu, Nils Froleyks, and Jasper Laumen.

## License

Copyright (C) 2023 - Present, Yuheng Su (gipsyh.icu@gmail.com). Distributed under the [BSD 3-Clause License](LICENSE); `src/general.rs` contains portions of Voiraig under the MIT License.
