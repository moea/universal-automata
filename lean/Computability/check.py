"""Check the optional Mathlib proofs with Lean 4.23.0 and a prepared Mathlib clone."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


LEAN = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.23.0"
MATHLIB = "37df177aaa770670452312393d4e84aaad56e7b6"
MODULES = ("Cone", "Occurrence", "Periodic", "FiniteStart", "Complete", "Audit")


EXTENDED = ("PacketBits", "Serialization", "Machine", "Post", "Source", "Compiler",
            "Packets", "Reductions", "Raw", "Language", "Bounded", "Parse",
            "Program", "Entries", "Queue", "Strong", "Marker")


def manifest(strong):
    def digest(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()

    return dict(toolchain=TOOLCHAIN, mathlib=MATHLIB, library=digest(strong / "sources.json"),
                sources={name: digest(LEAN / "Computability" / (name + ".lean"))
                         for name in MODULES + EXTENDED})


def mathlib_path(repo, env, full=False):
    def output(*cmd):
        return subprocess.check_output(cmd, cwd=repo, env=env, text=True).strip()

    if output("git", "rev-parse", "HEAD") != MATHLIB:
        raise SystemExit(f"Expected Mathlib {MATHLIB}")
    if output("git", "status", "--porcelain", "--untracked-files=no"):
        raise SystemExit("Use a Mathlib checkout without changes to tracked files")
    if (repo / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise SystemExit(f"Expected {TOOLCHAIN}")
    modules = ["Computability/Halting", "Computability/Reduce", "Data/Finite/Prod"]
    if full:
        modules.append("Computability/TMToPartrec")
    for module in modules:
        if not (repo / f".lake/build/lib/lean/Mathlib/{module}.olean").is_file():
            raise SystemExit(f"Missing Mathlib/{module}.olean. See README.md for cache setup.")
    return output("lake", "env", "printenv", "LEAN_PATH")


def check(out, mathlib, strong):
    env = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN)
    env.pop("LEAN_PATH", None)
    paths = [str(out)]
    if strong:
        if not all((strong / name).is_file() for name in ("GateScene.olean", "Strong.olean", "sources.json")):
            raise SystemExit("--strong must point to a retained combined Strong library")
        paths.append(str(strong))
    paths.append(mathlib_path(mathlib, env, bool(strong)))
    env["LEAN_PATH"] = os.pathsep.join(paths)
    out.mkdir(parents=True)

    def compile_module(cwd, name):
        target = out / (name + ".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        print(f"Checking {name}", flush=True)
        subprocess.run(["lean", "-s262144", "-o", target, name + ".lean"],
                       cwd=cwd, env=env, check=True)

    if not strong:
        for name in ("Basic", "Rules", "Bend", "Grid"):
            compile_module(LEAN, "Universal/" + name)
        for name in ("GatePlane", "GateScene"):
            compile_module(LEAN / "Strong/Common", name)
    for name in MODULES:
        compile_module(LEAN, "Computability/" + name)
    if strong:
        for name in EXTENDED:
            compile_module(LEAN, "Computability/" + name)
        (out / "sources.json").write_text(json.dumps(manifest(strong), indent=2, sort_keys=True) + "\n")
    return env["LEAN_PATH"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", required=True, type=Path, help="prepared Mathlib v4.23.0 clone")
    p.add_argument("--strong", type=Path, help="reuse a trusted Strong library and check its client")
    p.add_argument("--keep", type=Path, help="retain checked modules in a new directory")
    a = p.parse_args()
    if a.keep and a.keep.exists():
        p.error("--keep requires an unused directory")
    with tempfile.TemporaryDirectory() as tmp:
        out = a.keep.resolve() if a.keep else Path(tmp) / "checked"
        path = check(out, a.mathlib.resolve(), a.strong.resolve() if a.strong else None)
        if a.keep:
            print(f"LEAN_PATH={path}")


if __name__ == "__main__":
    main()
