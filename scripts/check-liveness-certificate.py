#!/usr/bin/env python3
"""Check a witness with Certifaiger, AIGER, and Kissat using portable Python.

Usage: check-liveness-certificate.py MODEL WITNESS --bin-dir /path/to/certifaiger/bin
A witness circuit is checked with Certifaiger, AIGER's aigsplit and aigtocnf, and
Kissat; a counterexample trace with AIGER's aigsim. The binary directory may also
be supplied through CERTIFAIGER_BIN. Otherwise, the tools are resolved on PATH. No
Linux-specific resource limiter is used.

This script is itself a checker command: set CERTIFAIGER to its absolute path
when running rIC3's optional certificate integration tests.
"""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


OBLIGATIONS = {
    "Reset",
    "Transition",
    "Safety",
    "Liveness",
    "Base",
    "Inductive",
    "Decrease",
    "Closure",
    "Consistent",
}


def find_tool(name, binary_directory):
    if binary_directory is not None:
        candidate = binary_directory / name
        if candidate.is_file() and os.access(candidate, os.X_OK):
            return str(candidate)
    else:
        candidate = shutil.which(name)
        if candidate is not None:
            return candidate
    raise RuntimeError(f"missing executable {name}; set CERTIFAIGER_BIN or --bin-dir")


def run(command, directory, timeout):
    result = subprocess.run(
        command, cwd=directory, capture_output=True, text=True, timeout=timeout
    )
    if result.returncode != 0:
        details = (result.stdout + result.stderr).strip()
        raise RuntimeError(
            f"{Path(command[0]).name} failed (exit {result.returncode})"
            + (f":\n{details}" if details else "")
        )
    return result.stdout


def check(model, witness, tools, timeout):
    with tempfile.TemporaryDirectory(prefix="ric3-certifaiger-") as temporary:
        directory = Path(temporary)
        combined = directory / "check.aig"
        output = run(
            [tools["certifaiger"], str(model), str(witness), str(combined)],
            directory,
            timeout,
        )
        if output:
            print(output, end="" if output.endswith("\n") else "\n", flush=True)
        run([tools["aigsplit"], "-n", str(combined), "split_"], directory, timeout)
        circuits = {p.stem: p for p in directory.glob("*.aig") if p != combined}
        if set(circuits) != OBLIGATIONS:
            missing = ", ".join(sorted(OBLIGATIONS - set(circuits))) or "none"
            extra = ", ".join(sorted(set(circuits) - OBLIGATIONS)) or "none"
            raise RuntimeError(
                f"unexpected Certifaiger obligations (missing: {missing}; extra: {extra}); "
                "use a Certifaiger version supporting liveness certificates"
            )
        valid = True
        for name, circuit in sorted(circuits.items()):
            cnf = circuit.with_suffix(".cnf")
            run([tools["aigtocnf"], str(circuit), str(cnf)], directory, timeout)
            result = subprocess.run(
                [tools["kissat"], "--quiet", str(cnf)],
                cwd=directory,
                capture_output=True,
                text=True,
                timeout=timeout,
            )
            accepted = result.returncode == 20
            print(f"{name}: {'PASS' if accepted else 'FAIL'}", flush=True)
            if not accepted:
                details = (result.stdout + result.stderr).strip()
                print(f"Kissat exited {result.returncode}: {details}", file=sys.stderr)
            valid &= accepted
        print("Certificate check passed" if valid else "Certificate check failed")
        return 0 if valid else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--bin-dir", type=Path, default=os.environ.get("CERTIFAIGER_BIN"))
    parser.add_argument(
        "--timeout", type=float, help="maximum seconds per tool invocation (default: unlimited)"
    )
    args = parser.parse_args()
    if args.timeout is not None and args.timeout <= 0:
        parser.error("--timeout must be positive")
    model, witness = args.model.expanduser().resolve(), args.witness.expanduser().resolve()
    for path in (model, witness):
        if not path.is_file():
            parser.error(f"missing input file: {path}")
    binary_directory = args.bin_dir.expanduser().resolve() if args.bin_dir else None
    try:
        # A witness circuit starts with its AIGER header; anything else is a trace.
        with witness.open("rb") as file:
            if file.read(4) not in (b"aag ", b"aig "):
                aigsim = find_tool("aigsim", binary_directory)
                run([aigsim, "-c", str(model), str(witness)], witness.parent, args.timeout)
                print("Counterexample check passed")
                return 0
        tools = {
            name: find_tool(name, binary_directory)
            for name in ("certifaiger", "aigsplit", "aigtocnf", "kissat")
        }
        return check(model, witness, tools, args.timeout)
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as error:
        print(f"Certificate check error: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
