"""Rebuild the Lean proof in a pinned Mathlib environment.

Run with 'lake env python3 verify_diameter.py ...' so Lean and Mathlib match.
All non-library sources needed for the chosen root must be under --source.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess


REGISTRY_MODULE = "OMAStatements.S_oeis_a290642"
REGISTRY_ROOT = "RegistrySolution"
STANDALONE_ROOT = "MalkisDiameter"
SHARPNESS_ROOT = "ThreeNecessary"
UNIFORM_ROOT = "UniformBound"
LIBRARIES = ("Mathlib", "Lean", "Init")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDITED_THEOREMS = {
    STANDALONE_ROOT: {"MalkisDiameter.exact_diameter": AXIOMS},
    REGISTRY_ROOT: {"OMA.solution": AXIOMS},
    SHARPNESS_ROOT: {"MalkisNecessary.sharp_example": AXIOMS},
    UNIFORM_ROOT: {
        "MalkisDiameter.Padding.attainable_succ": {"propext", "Quot.sound"},
        "MalkisDiameter.uniform_upper_bound": AXIOMS,
    },
}


def source_for(directory, name):
    return directory.joinpath(*name.split(".")).with_suffix(".lean")


def source_order(directory, roots, registry):
    ordered = {}
    pending = set()

    def visit(name):
        if name in ordered or name.split(".")[0] in LIBRARIES:
            return
        if name in pending:
            raise ValueError("Cyclic module dependency at " + name)
        pending.add(name)
        path = registry if name == REGISTRY_MODULE else source_for(directory, name)
        for dep in re.findall(r"^import +([\w.]+)", path.read_text(), re.MULTILINE):
            visit(dep)
        pending.remove(name)
        ordered[name] = path

    for root in roots:
        visit(root)
    return ordered


def check_axioms(module, output):
    for theorem, expected in AUDITED_THEOREMS.get(module, {}).items():
        pattern = rf"'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]"
        audit = re.search(pattern, output)
        if not audit or {a.strip() for a in audit[1].split(",")} != expected:
            raise SystemExit("Unexpected or missing axiom audit for " + theorem)


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--original-statement", type=Path,
                        help="Check the registered wrapper using the pinned official statement.")
    args = parser.parse_args()
    source = args.source.resolve()
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    if "version 4.33.1" not in subprocess.check_output(["lean", "--version"], text=True):
        raise SystemExit("Lean 4.33.1 is required.")
    registry = source_for(source, REGISTRY_MODULE)
    root = STANDALONE_ROOT
    if args.original_statement:
        registry = args.original_statement.resolve()
        root = REGISTRY_ROOT
        digest = hashlib.sha256(registry.read_bytes()).hexdigest()
        if digest != "f9452ee160fd06fb07253fb45770cc278da73704d886678f6c82f9dc304c1375":
            raise SystemExit("Original statement differs from the pinned byte sequence.")
    environment = dict(os.environ)
    environment["LEAN_PATH"] = os.pathsep.join([str(build), environment.get("LEAN_PATH", "")])
    order = source_order(source, (SHARPNESS_ROOT, UNIFORM_ROOT, root), registry)
    for i, (name, path) in enumerate(order.items(), 1):
        lean_root = source
        if name == REGISTRY_MODULE:
            lean_root = build / "statement-source"
            pinned = source_for(lean_root, REGISTRY_MODULE)
            pinned.parent.mkdir(parents=True, exist_ok=True)
            pinned.write_bytes(path.read_bytes())
            path = pinned
        target = source_for(build, name).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        print(f"[{i}/{len(order)}] {name}", flush=True)
        out = subprocess.run(["lean", "-j", "1", "-DmaxErrors=1", "--root=" + str(lean_root),
                              "-o", str(target), str(path)], env=environment,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(out.stdout, end="", flush=True)
        out.check_returncode()
        check_axioms(name, out.stdout)


if __name__ == "__main__":
    run()
