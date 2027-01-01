"""Check the literal planar printers and census Theorem 7.2 against a trusted joint build."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
sys.path.insert(0, str(LEAN))
from Computability.check import MATHLIB, TOOLCHAIN, mathlib_path


PRINTERS = ("LogspaceAccess", "PrintedRectangles", "WindowRectangles", "WindowPrinter", "PrintedPlane",
            "PixelAccess", "ChangePrinter", "DistinctObservers", "PlanarPrinter")
COMPUTABILITY = ("Cone", "Occurrence", "PacketBits", "Serialization", "Raw",
                 "Language", "Post", "Interpreter", "TheoremL")


def modules():
    # Rule54 modules use unqualified imports. Computability imports use the
    # full Computability.* namespace, so Lean needs two source roots.
    for name in PRINTERS:
        yield HERE, name
    for name in COMPUTABILITY:
        yield LEAN, "Computability/" + name


def manifest(joint):
    def digest(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()

    sources = [root / (name + ".lean") for root, name in modules()]
    return dict(toolchain=TOOLCHAIN, mathlib=MATHLIB,
                proofs=digest(joint / "proofs/sources.json"),
                planar=digest(joint / "planar/sources.json"),
                sources={p.relative_to(LEAN).as_posix(): digest(p) for p in sources})


def lean_path(out, joint, mathlib, env):
    """Use the same module search order as the compact planar replay."""
    proofs = joint / "proofs"
    planar = joint / "planar"
    main = joint / "main/.lake/build/lib/lean"
    upstream = joint / "upstream"
    for path in (proofs / "AlarmRectanglePrinter.olean", proofs / "PlanarRows.olean",
                 proofs / "replay/Rule54Native.olean", planar / "PlanarLogspace.olean",
                 main / "Universal/Basic.olean", upstream / ".verify/Rule54Lean/U15Universal.olean",
                 upstream / "lean-toolchain", proofs / "sources.json", planar / "sources.json"):
        if not path.is_file():
            raise SystemExit(f"Missing {path}. Use a joint --occurrence build with the planar replay.")
    if (upstream / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise SystemExit(f"Expected a joint build with {TOOLCHAIN}")
    for folder, program in ((proofs, "original"), (planar, "planar")):
        if json.loads((folder / "sources.json").read_text())["program"] != program:
            raise SystemExit(f"Expected the {program} build in {folder}")
    paths = (out, planar, main, proofs / "replay", upstream / ".verify", proofs,
             mathlib_path(mathlib, env, full=True))
    return os.pathsep.join(map(str, paths))


def check(out, joint, mathlib):
    env = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN)
    env.pop("LEAN_PATH", None)
    env["LEAN_PATH"] = lean_path(out, joint, mathlib, env)
    inputs = manifest(joint)
    out.mkdir(parents=True)
    for root, name in modules():
        print(f"Checking {name}", flush=True)
        target = out / (name + ".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run(["lean", "-j2", "-s262144", "-o", target, name + ".lean"],
                                cwd=root, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
            raise SystemExit(f"Admitted proof in {name}")
    if inputs != manifest(joint):
        raise SystemExit("Proof inputs changed during checking")
    (out / "sources.json").write_text(json.dumps(inputs, sort_keys=True, indent=2) + "\n")
    return env["LEAN_PATH"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--joint", required=True, type=Path,
                        help="retained Rule54 --occurrence build including the planar replay")
    parser.add_argument("--mathlib", required=True, type=Path, help="prepared Mathlib v4.23.0 clone")
    parser.add_argument("--keep", type=Path, help="retain checked modules in a new directory")
    args = parser.parse_args()
    if args.keep and args.keep.exists():
        parser.error("--keep requires an unused directory")
    with tempfile.TemporaryDirectory() as tmp:
        out = args.keep.resolve() if args.keep else Path(tmp) / "printed"
        path = check(out, args.joint.resolve(), args.mathlib.resolve())
        if args.keep:
            print(f"LEAN_PATH={path}")


if __name__ == "__main__":
    main()
