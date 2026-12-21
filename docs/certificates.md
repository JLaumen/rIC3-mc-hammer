# Checking certificates

`ric3 check model.aig --cert witness.aag portfolio` writes a certificate when the model is decided: a witness circuit for `UNSAT`, or a counterexample trace for `SAT`. An `UNKNOWN` result has no certificate. This page explains how to check one.

## Set up the checker

You need Python 3, this repository (the check script is not in the release archives), and [Certifaiger](https://github.com/Froleyks/certifaiger) **10.3.1**. Version 10.4 does not work, because it replaced one of the liveness checks (`Consistent`) with a different one (`Stable`).

From the root of this repository:

```sh
git clone https://github.com/Froleyks/certifaiger ../certifaiger
git -C ../certifaiger checkout 29d6d3fe4cbac4b9fb6535326c8caf01ff2bd1a4
make -C ../certifaiger
```

The build links statically, so it needs a static C library. If it stops with `cannot find -lc` on Fedora, install `glibc-static`, delete `../certifaiger/build`, and configure without a static `certifaiger` before running `make` again:

```sh
cmake -DCMAKE_BUILD_TYPE=Release -DCHECK=ON -S ../certifaiger -B ../certifaiger/build
```

## Check a certificate

```sh
python3 scripts/check-liveness-certificate.py model.aig witness.aag --bin-dir ../certifaiger/bin
```

The script accepts both kinds of certificate, for safety and for liveness:

- **Witness circuit**: Certifaiger generates nine proof obligations, and the script has the SAT solver Kissat prove each of them. Running `certifaiger` alone only generates the obligations.
- **Counterexample trace**: `aigsim` replays the trace on the model.

It ends with `Certificate check passed` or `Counterexample check passed`, and exits with an error otherwise.

## Check from `ric3`

With `--certify`, `ric3` runs the checker itself and exits with an error if the check fails:

```sh
export CERTIFAIGER="$PWD/scripts/check-liveness-certificate.py"
export CERTIFAIGER_BIN="$PWD/../certifaiger/bin"
ric3 check model.aig --cert witness.aag --certify portfolio
```

The test suite and the fuzzer use the same two variables.

If `CERTIFAIGER` is not set, `--certify` uses upstream rIC3's Docker image `ghcr.io/gipsyh/certifaiger`, which you have to pull first. Its Certifaiger version may not support these liveness certificates.

## Prepare the model

Two kinds of models need a change before they can be certified. Give the changed model to both `ric3` and the checker.

- **Gaps in the numbering**: Certifaiger expects the inputs to be numbered consecutively, directly followed by the latches. Convert other `.aag` files with `aigtoaig`, which is built with Certifaiger.
- **Empty justice property without fairness constraints**: every infinite run violates such a property, and the certificate format has no place for its proof. `ric3` can check it and write a trace, but refuses to write a witness circuit. Give the property a single constant-true literal instead: in ASCII AIGER, change its size from `0` to `1` and add the literal `1`.

## Options for difficult models

`general` allows a justice property a limited number of rounds (its *budget*) and raises the limit through 0, 1, 2, 4, … until it finds an answer. These options control the search:

| Option | Effect |
| --- | --- |
| `--max-budget N` | Stop after budget `N`, with `UNKNOWN` if it does not decide. Large budgets can take much memory. |
| `--workers N` | Try `N` budgets in parallel. The default is 4, or the number of cores if that is lower. |
| `--group-workers N` | For models with several justice properties and no fairness constraints: `N` workers check single properties while one checks all of them together. The default is the number of cores minus one. |
| `--time-limit N` | Stop after `N` seconds. |

`general` always checks all properties together, so it rejects `--prop`.

To run one liveness engine with the portfolio's preprocessing, add `--config live_rlive`, `--config live_l2s`, or `--config live_general` after `portfolio`.
