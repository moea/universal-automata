"""Read the proof-index declarations from the retained Lean environments.

A module name alone is ambiguous between hosts, layouts and programs. Import
one audit per process and keep the defining module and type for every entry.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

from proofs import LEAN, RESULTS, ROOT

# Lean checks the quoted identifiers in the same environment as their audit.
QUERY = """
import Lean.Elab.Command
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option pp.privateNames true
set_option pp.proofs true
run_cmd do
  let names := #[NAMES]
  liftTermElabM do
    let env ← getEnv
    for name in names do
      let ci ← getConstInfo name
      let some idx := env.getModuleIdxFor? name | throwError "Missing module for {name}"
      let type ← Meta.ppExpr ci.type
      let row := Json.mkObj [("name", toJson ci.name.toString),
        ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
        ("type", toJson (type.pretty 120))]
      IO.println ("DECL " ++ row.compress)
"""


def query(root, paths, toolchain, names):
    code = f"import {root}\n" + QUERY.replace("NAMES", ", ".join("``" + n for n in sorted(names)))
    env = dict(os.environ, ELAN_TOOLCHAIN=toolchain, LEAN_PATH=os.pathsep.join(map(str, paths)))
    result = subprocess.run(["lean", "-s", "262144", "--stdin"], input=code, cwd=LEAN,
                            text=True, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError("\n".join(l for l in result.stdout.splitlines() if not l.startswith("DECL ")))
    rows = [json.loads(l[5:]) for l in result.stdout.splitlines() if l.startswith("DECL ")]
    if {row["name"] for row in rows} != set(names) or len(rows) != len(names):
        raise ValueError(f"Unexpected declarations from {root}")
    for row in rows:
        if row["module"] != names[row["name"]]:
            raise ValueError(f"{row['name']} came from {row['module']}, expected {names[row['name']]}")
    return rows


def environments(joint, nine, serial, main, library, effective, mathlib):
    # Main uses a different toolchain. The other builds share the pinned compiler.
    yield "Main", "Audit", [main], (LEAN / "lean-toolchain").read_text().strip(), {"Main"}
    toolchain = (joint / "upstream/lean-toolchain").read_text().strip()
    yield "Library", "Strong", [library], toolchain, {"Library"}

    sys.path.insert(0, str(LEAN))
    from Computability import check
    from Rule54 import printed
    if json.loads((effective / "sources.json").read_text()) != check.manifest(library):
        raise ValueError("Stale Mathlib supplement or different Strong library")
    env = dict(os.environ, ELAN_TOOLCHAIN=toolchain)
    env.pop("LEAN_PATH", None)
    paths = check.mathlib_path(mathlib, env, full=True).split(os.pathsep)
    yield "Mathlib", "Computability.Marker", [effective, library, *paths], toolchain, {"Mathlib", "Marker"}

    printers = joint / "printed"
    if json.loads((printers / "sources.json").read_text()) != printed.manifest(joint):
        raise ValueError("Stale Printed supplement or different joint or planar build")
    paths = printed.lean_path(printers, joint, mathlib, env).split(os.pathsep)
    yield "Printed", "Computability.TheoremL", paths, toolchain, {"Printed"}

    def libs(path):
        return [path / "main/.lake/build/lib/lean", path / "upstream/.verify"]

    common = [*libs(joint), joint / "proofs/replay"]
    proofs = joint / "proofs"
    yield "Joint", "Audit", [proofs, *common], toolchain, {"Joint", "Occurrence"}
    for variant in ("Early", "Loader", "Loader2", "Combined", "Combined2", "Planar"):
        paths = [joint / variant.lower(), *common]
        if variant in ("Early", "Combined", "Combined2"):
            paths.append(joint / "interior")
        if variant == "Planar":
            paths.append(proofs)
        yield variant, "PlanarAudit" if variant == "Planar" else "Audit", paths, toolchain, {variant}
    for layout, base, root in (("nine", nine, "AuditStrong"), ("serial", serial, "SerialAudit")):
        for rule in ("453", "461"):
            paths = [base / ("Rule" + rule), *libs(base if (base / "upstream").exists() else joint)]
            yield f"{layout}-{rule}", root, paths, toolchain, {"Bounds", "Serial" if layout == "serial" else rule}


def export(joint, nine, serial, main, library, effective, mathlib):
    index = {(audit, file, name) for rows in RESULTS.values() for _, audit, file, name in rows}
    covered, result = set(), {}
    for build, root, paths, toolchain, audits in environments(joint, nine, serial, main, library, effective, mathlib):
        names = {}
        for audit, file, name in index:
            if audit not in audits:
                continue
            module = Path(file).name
            # Printed imports both Rule54 basenames and qualified Computability modules.
            if audit == "Main" or file.startswith("Computability/"):
                module = file.replace("/", ".")
            elif audit in {"Early", "Loader", "Loader2", "Combined", "Combined2"} and "/variants/" not in file:
                module = "Variant." + module
            elif audit == "Serial" and "/Rule" in file and f"/Rule{build[-3:]}/" not in file:
                continue
            if names.setdefault(name, module) != module:
                raise ValueError(f"Conflicting sources for {build} {name}")
            covered.add((audit, file, name))
        rows = query(root, paths, toolchain, names)
        result[build] = dict(toolchain=toolchain, root=root, declarations=rows)
        print(f"{build}: {len(rows)} declarations", flush=True)
    if covered != index:
        raise ValueError(f"Missing proof-index entries: {sorted(index - covered)}")
    return result


def build_args(parser):
    parser.add_argument("--mathlib", type=lambda x: Path(x).resolve(), required=True,
                        help="Mathlib v4.23.0 checkout with its compiled dependencies")
    parser.add_argument("--effective", type=lambda x: Path(x).resolve(),
                        default=LEAN / "Computability/.lake/build/lib/lean",
                        help="retained Mathlib supplement containing Computability/Marker.olean")
    parser.add_argument("--library", type=lambda x: Path(x).resolve(),
                        default=LEAN / "Strong/.lake/build/lib/lean",
                        help="merged finite-start library containing Strong.olean")
    parser.add_argument("--main", type=lambda x: Path(x).resolve(), default=LEAN / ".lake/build/lib/lean",
                        help="retained Main library containing Audit.olean")
    parser.add_argument("--joint", type=lambda x: Path(x).resolve(), required=True,
                        help="retained joint build including planar/ and printed/ (see papers/README.md)")
    for name in ("nine", "serial"):
        parser.add_argument("--" + name, type=lambda x: Path(x).resolve(), required=True,
                            help=f"retained {name} build (see papers/README.md)")


def write(data):
    (ROOT / "declarations.json").write_text(
        json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    build_args(parser)
    args = parser.parse_args()
    write(export(**vars(args)))
