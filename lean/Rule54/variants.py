"""Replay either alternate Rule 54 compiler in a separate Lean environment.

Use a trusted kernel cache from check.py --keep. We rebuild the dependency
closure of Stations under distinct module names. No cache file is modified.
The final theorem is about elementary Rule 54, with the original source,
a different cyclic program, and (for the loader) a different seed.
Use --keep to inspect the generated sources.
"""
import argparse
from contextlib import nullcontext
from functools import lru_cache
import os
from pathlib import Path
import re
import tempfile

from check import HERE, check, verified_sources, write_sources
from kernel.replay import defer_reports

TEMPLATES = HERE / "variants"


def prefix(text, stop, namespace):
    """Omit later theorems about decoding a continuing U15 trajectory."""
    before, found, _ = text.partition(stop)
    if not found:
        raise ValueError(stop)
    return before + f"end Rule54Lean.{namespace}\n"


def adapt(module, text, loader):
    if module == "QueueTransfer":
        # The prefix reconstructs the row from three explicit words.
        text = text[:text.index("/-- All compiled rows agree")] + "end CA.Weak\n"
        text = text.replace("import Pairs\nimport Universal.Plane\n", "").replace("Detector CA.Strip54", "Detector")
    if module == "Rule54Lean.CheckpointSimulation":
        text = prefix(text, "/-- Exactly what the physical sweep", "Checkpoint")
    if module == "Rule54Lean.UniversalCheckpoint":
        text = prefix(text, "/-- Every finite ordinary Turing", "UniversalCheckpoint")
    if module == "Rule54Lean.Stations":
        if loader:
            text = "import LogspaceSchedule\n" + text
            text = text.replace("def seed (s :", "def seed (_s :").replace(
                "Weighted.encode (SourceMachine.initial s t)",
                "Detector.Loader.compact t (Detector.Loader.width t)")
        else:
            text = "import EarlyRules\n" + text
    if module.startswith("Rule54Lean.") or module in {"Orbit", "ReadPhase", "Physical"}:
        if loader:
            text = text.replace("SourceMachine.codedRules", "Detector.Loader.rules")
            text = text.replace("Weighted.run codedRules", "Weighted.run Detector.Loader.rules")
        else:
            text = text.replace("codedRules", "earlyRules")
    if loader:
        if module in {"Rule54Lean.InitialClock", "Rule54Lean.FirstRead"}:
            # Both lemmas used to name the original input word explicitly.
            text = re.sub(r"have h := Weighted.seed_ones .*SourceMachine.symbolCode\)\s*"
                          r"change (3\s*≤\s*\(Stations.seed .*?\).count true) at h",
                          r"have h : \1 := Weighted.seed_ones _", text)
        if module == "Rule54Lean.SignedRoute":
            # Keep congruence from unfolding the scheduled loader word.
            text = text.replace("have hs : boundary (start w)=firstRead w",
                                "have hs (w : List Bool) : boundary (start w)=firstRead w")
        if module == "Physical":
            text = text[:text.index("theorem compiled")] + "end Detector\n"
        if module == "Complete":
            return (TEMPLATES / "LoaderGeometry.lean").read_text()
        if module in {"Unrestricted", "ShortDetector"}:
            text = text.replace("halting_iff, Stations.bit, ←compiled", "loaded_iff, Stations.bit")
        return defer_reports(text)
    if module in {"Result", "Complete", "Unrestricted", "ShortDetector"}:
        text = text.replace("halting_iff", "EarlyMarker.halting")
    if module == "FreePhase":
        return (TEMPLATES / "EarlyPhase.lean").read_text()
    if module in {"FreeProgram", "FreeAlign", "FreeWord", "FreeSamples", "ShortSamples", "ShortDetector"}:
        text = text.replace("106009", "2049").replace("bit9", "bit8")
        text = text.replace("reach+9", "reach+8").replace("reach+2)).getLsbD 2", "reach+2)).getLsbD 3")
        text = text.replace("(pos _ _).1,show 4*(q-reach+2)+1", "(pos _ _).2.2,show 4*(q-reach+2)")
        # The earlier marker reads bit 8 rather than bit 9 of the station.
        text = text.replace("reach+8)%4 = 1", "reach+8)%4 = 0")
    if module == "Unrestricted":
        text = text.replace("7114177158185", str(4 * (2049 * 2**24 + 2**23 + 9996) - 6))
    return defer_reports(text)


def replay(cache, out, loader):
    upstream = cache / "upstream"
    verified_sources(upstream, out)
    paths = (out, cache / "main/.lake/build/lib/lean", cache / "proofs/replay", upstream / ".verify")
    env = dict(os.environ, ELAN_TOOLCHAIN=(upstream / "lean-toolchain").read_text().strip(),
               LEAN_PATH=os.pathsep.join(map(str, paths)))

    selected = {}

    @lru_cache(None)
    def build(module):
        if module == "LiteralWord":
            # Compile the same reference file as the original program.
            # Its imports and definitions do not depend on a station bank.
            selected[module] = HERE / "LiteralWord.lean"
            check(module, HERE, out, env, threads=1)
            return module
        # The unchanged core (including BulkCases and the collision replay)
        # has no dependency on the program or its stations.
        name = module.replace(".", "/")
        upstream_module = module.startswith("Rule54Lean.")
        src = (upstream if upstream_module else HERE) / (name + ".lean")
        if not src.is_file():
            return module
        text = adapt(module, src.read_text(), loader)
        rewritten = re.sub(r"^import (\S+)", lambda m: "import " + build(m[1]), text, flags=re.M)
        if upstream_module and module != "Rule54Lean.Stations" and rewritten == text:
            return module
        dst = out / "Variant" / (name + ".lean")
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_text(rewritten)
        selected["Variant." + module] = dst
        check("Variant/" + name, out, out, env, threads=1)
        return "Variant." + module

    build("UnrestrictedWords")
    build("ShortDetector")
    if loader:
        build("CommonWord")
        build("TuringLogspace")
    entry = "LoaderAudit" if loader else "EarlyAudit"
    selected[entry] = TEMPLATES / f"{entry}.lean"
    report = check(entry, TEMPLATES, out, env)
    folder = TEMPLATES
    if loader:
        # Include the printer and the physical occurrence theorem in the
        # same traversal of the collision proofs.
        source = (TEMPLATES / "Audit.lean").read_text()
        marker = "let names := #["
        if source.count(marker) != 1 or "Detector.Loader.tape_eight" not in report:
            raise RuntimeError("Missing loader theorem or audit list")
        extra = ("\n    ``Detector.Unrestricted.batch_literal, ``Detector.Unrestricted.batch_length,"
                 "\n    ``Detector.Unrestricted.padded_literal, ``Detector.Unrestricted.target_literal,"
                 "\n    ``Detector.Unrestricted.literal_occurrence,"
                 "\n    ``Detector.Loader.middle_linear, ``Detector.Loader.Printable.to_turing,"
                 "\n    ``Detector.Loader.tape_words, ``Detector.Loader.tape_serialized, ``Detector.Loader.tape_eight,")
        (out / "Audit.lean").write_text("import LoaderAudit\n" + source.replace(marker, marker + extra))
        folder = out
    selected["Audit"] = folder / "Audit.lean"
    result = check("Audit", folder, out, env)
    if "Variant axioms:" not in result:
        raise SystemExit("Missing variant axiom report")
    write_sources(out, "loader" if loader else "early", selected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", choices=["early", "loader"])
    parser.add_argument("--reuse", type=Path, required=True)
    parser.add_argument("--keep", type=Path, help="new directory for generated files")
    args = parser.parse_args()
    if args.keep:
        args.keep.mkdir()
    with (nullcontext(args.keep) if args.keep else tempfile.TemporaryDirectory()) as work:
        replay(args.reuse.resolve(), Path(work).resolve(), args.program == "loader")
