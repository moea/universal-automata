"""Replay an alternate Rule 54 compiler in a separate Lean environment.

Use a trusted kernel cache from check.py --keep. We rebuild the dependency
closure of Stations under distinct module names. No cache file is modified.
The final theorem is about elementary Rule 54, with the original source,
a different cyclic program, and (for the loader) a different seed.
Use --keep to inspect the generated sources and changes.patch.
The planar replay uses a check.py --occurrence build. It imports the
original census and the compact bank in the same kernel environment.
"""
import argparse
from contextlib import nullcontext
from difflib import unified_diff
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import tempfile

from check import HERE, check, verified_sources, write_sources
from kernel.replay import defer_reports

TEMPLATES = HERE / "variants"


# Each retained prefix ends before a theorem about the original compiler.
# Index declarations by name so editing their documentation is harmless.
PREFIXES = {
    "QueueTransfer": ("queue_agrees", "CA.Weak"),
    "Rule54Lean.CheckpointSimulation": ("u15_if_sweep", "Rule54Lean.Checkpoint"),
    "Rule54Lean.UniversalCheckpoint": ("ordinary_if_sweep", "Rule54Lean.UniversalCheckpoint"),
}


def prefix(text, theorem, namespace):
    """Drop a top-level theorem, its optional doc comment and all later declarations."""
    sites = list(re.finditer(rf"^theorem\s+{re.escape(theorem)}\b", text, re.M))
    if len(sites) != 1:
        raise ValueError(f"{namespace}: expected one theorem {theorem}")
    before = text[:sites[0].start()]
    if before.rstrip().endswith("-/"):
        start = before.rfind("\n/--")
        if start >= 0 and before[start:].count("-/") == 1:
            before = before[:start + 1]
    return before + f"end {namespace}\n"


# Pin the sites where the replay substitutes a new transition table.
RULES = {"Rule54Lean." + name: count for name, count in {
    "StationBounds": 1, "Stations": 2, "Ports": 5, "Clearance": 3,
    "TraceFlights": 2, "PhysicalPorts": 5, "Itinerary": 5, "SignedRoute": 2,
    "PhysicalSweep": 1, "Store": 3}.items()}
RULES.update(ReadPhase=2, Physical=1)


def adapt(module, text, program):
    loader = program in {"loader", "combined"}
    short = program in {"early", "combined"}
    combined = program == "combined"

    def edit(old, new, count=1):
        nonlocal text
        if text.count(old) != count:
            raise ValueError(f"{module}: expected {count} occurrences of {old!r}")
        text = text.replace(old, new)

    if module in PREFIXES:
        text = prefix(text, *PREFIXES[module])
    if module == "CommonWord":
        # All three replayed proofs use the same model as the original.
        # Lean checks the entire bank, marker and seed against this choice.
        edit("abbrev profile : BankModel.Choice := .original",
             f"abbrev profile : BankModel.Choice := .{program}")
    if module == "QueueTransfer":
        # The prefix reconstructs the row from three explicit words.
        edit("import Pairs\nimport Universal.Plane\n", "")
        edit("Detector CA.Strip54", "Detector")
    if module == "Rule54Lean.Stations":
        if loader:
            text = ("import CombinedRules\n" if combined else "import LogspaceSchedule\n") + text
            edit("def seed (s :", "def seed (_s :")
            edit("Weighted.encode (SourceMachine.initial s t)",
                 "Detector.Loader.compact t (Detector.Loader.width t)")
        else:
            text = "import EarlyRules\n" + text
    table = "Detector.Combined.rules" if combined else "Detector.Loader.rules"
    if module in RULES:
        edit("SourceMachine.codedRules", table if loader else "SourceMachine.earlyRules", RULES[module])
    if module == "Orbit":
        edit("Weighted.run codedRules", "Weighted.run " + (table if loader else "earlyRules"))
    if combined and module == "EarlyMarker":
        edit("import EarlyRules", "import CombinedRules")
        edit("emit earlyRules", "emit Combined.rules")
    if loader:
        if module in {"Rule54Lean.InitialClock", "Rule54Lean.FirstRead"}:
            # Let Lean infer the seed from the same goal for either bank.
            # Match exactly the two uses of the original explicit encoding.
            args, goal = {
                "Rule54Lean.InitialClock": ("s t", "3≤(Stations.seed s t).count true"),
                "Rule54Lean.FirstRead": ("state tape", "3 ≤ (Stations.seed state tape).count true"),
            }[module]
            edit(f"have h := Weighted.seed_ones ((SourceMachine.encode {args} false).map "
                 f"SourceMachine.symbolCode)\n  change {goal} at h",
                 f"have h : {goal} := Weighted.seed_ones _")
        if module == "Rule54Lean.SignedRoute":
            # Keep congruence from unfolding the scheduled loader word.
            edit("have hs : boundary (start w)=firstRead w",
                 "have hs (w : List Bool) : boundary (start w)=firstRead w")
        if module == "Physical":
            text = prefix(text, "compiled", "Detector")
        if module == "Complete":
            text = (TEMPLATES / "LoaderGeometry.lean").read_text()
            if combined:
                proof = "Loader.Signal.halting_iff M z _ (Loader.width_spec _)"
                edit(proof, f"({proof}).trans (Combined.first_signal _).symm")
        if module in {"Unrestricted", "ShortDetector"}:
            edit("halting_iff, Stations.bit, ←compiled", "loaded_iff, Stations.bit",
                 2 if module == "Unrestricted" else 1)
    elif module in {"Result", "Complete", "Unrestricted", "ShortDetector"}:
        edit("halting_iff", "EarlyMarker.halting", 2 if module == "Unrestricted" else 1)
    if short:
        if module == "FreePhase":
            text = (TEMPLATES / "EarlyPhase.lean").read_text()
        for token, replacement, counts in [
            ("L-106009", "L-2049", dict(FreeProgram=1, FreeAlign=2, ShortDetector=2)),
            ("((106009:Nat):Int) = 106009 by rfl", "((2049:Nat):Int) = 2049 by rfl",
             dict(FreeProgram=1, FreeWord=1)),
            ("reference (-106009)", "reference (-2049)", dict(FreeWord=1)),
            ("(-reach+2)/Grid.P = -106009 by", "(-reach+2)/Grid.P = -2049 by", dict(FreeWord=1)),
            ("reach : Int := 106009 * Layout.P", "reach : Int := 2049 * Layout.P", dict(FreeSamples=1)),
            ("bit9 (Layout.leftWord", "bit8 (Layout.leftWord", dict(FreeProgram=1)),
            ("reach+9", "reach+8", dict(FreeWord=2, FreeSamples=2, ShortSamples=1, ShortDetector=4)),
            ("reach+2)).getLsbD 2", "reach+2)).getLsbD 3", dict(FreeWord=2, FreeSamples=1)),
            ("(pos _ _).1,show 4*(q-reach+2)+1", "(pos _ _).2.2,show 4*(q-reach+2)", dict(FreeSamples=1)),
            ("reach+8)%4 = 1", "reach+8)%4 = 0", dict(ShortDetector=1)),
            ("length : Nat := 7114177158185\n", "length : Nat := 137539656746\n", dict(Unrestricted=1)),
        ]:
            if module in counts:
                edit(token, replacement, counts[module])
    return defer_reports(text)


def compare_targets(out, reference):
    """Check that both proofs use the same literal target and its support code."""
    current = json.loads((out / "sources.json").read_text())
    other = json.loads((reference / "sources.json").read_text())
    short = current["program"] == "combined"
    expected = "early" if short else "original"
    if other["program"] != expected:
        raise ValueError(f"{reference}: expected the {expected} program")
    for key in ("upstream", "upstream_sha256"):
        if current[key] != other[key]:
            raise ValueError(f"Different {key} in {out} and {reference}")
    # ShortLiteral imports LiteralWord for the expansion into stations.
    modules = ("LiteralWord", "ShortLiteral") if short else ("LiteralWord",)
    for name in modules:
        digest = current["module_sha256"][name]
        if digest != other["module_sha256"][name]:
            raise ValueError(f"Different {name} in {out} and {reference}")
        print(f"{name} matches {expected} (SHA-256 {digest})")


def compact_namespace(module, text):
    """Isolate only the declarations downstream of the changed bank.

    The two programs share Rule 54, machines, packets and transducers.
    Reopen the shared namespaces shadowed by a bank-specific extension.
    """
    opens = ["_root_.Rule54Lean"]
    if module == "Rule54Lean.GridStart":
        opens.append("_root_.Rule54Lean.Grid")
    if module == "Rule54Lean.FirstRead":
        text = text.replace("open Rule54Lean.Grid (origin row put)",
                            "open _root_.Rule54Lean.Grid (origin row put)")
    if module == "TuringLogspace":
        opens.append("_root_.Detector.TM")
    if not module.startswith("Rule54Lean."):
        hide = {"LogspaceSignal": " hiding prod", "LogspaceCompile": " hiding start"}
        opens.append("_root_.Detector" + hide.get(module, ""))
    if module in {"LogspaceSignal", "LogspaceSize", "LogspaceCompile", "TuringLogspace"}:
        opens.append("_root_.Detector.Loader")
    if module in {"Reduction", "QueueTransfer", "UnrestrictedWords", "PrintLayout",
                  "LogspaceCompile", "TuringLogspace"}:
        opens.append("_root_.CA _root_.CA.Weak")
    start = list(re.finditer(r"^import \S+.*\n", text, re.M))[-1].end()
    header = "\nnamespace Compact\n" + "".join(f"open {name}\n" for name in opens)
    return text[:start] + header + text[start:] + "\nend Compact\n"


def replay(cache, out, program):
    planar = program == "planar"
    loader = program in {"loader", "combined"}
    upstream = cache / "upstream"
    verified_sources(upstream, out)
    paths = (out, cache / "main/.lake/build/lib/lean", cache / "proofs/replay", upstream / ".verify")
    if planar:
        proofs = cache / "proofs"
        if not all((proofs / f"{m}.olean").is_file() for m in ("PlanarRows", "AlarmPrinter")):
            raise SystemExit("The planar replay needs a retained check.py --occurrence build")
        paths += (proofs,)
    env = dict(os.environ, ELAN_TOOLCHAIN=(upstream / "lean-toolchain").read_text().strip(),
               LEAN_PATH=os.pathsep.join(map(str, paths)))

    selected = {}
    changes = {}

    @lru_cache(None)
    def build(module):
        if module in {"Instance", "LiteralWord", "ShortLiteral"}:
            if module == "ShortLiteral":
                build("LiteralWord")
            # Compile the same reference file as the original program.
            # Its imports and definitions do not depend on a station bank.
            selected[module] = HERE / f"{module}.lean"
            check(module, HERE, out, env, threads=1)
            return module
        # The unchanged core (including BulkCases and the collision replay)
        # has no dependency on the program or its stations.
        name = module.replace(".", "/")
        upstream_module = module.startswith("Rule54Lean.")
        src = (upstream if upstream_module else HERE) / (name + ".lean")
        if not src.is_file():
            return module
        original = src.read_text()
        text = adapt(module, original, "loader" if planar else program)
        rewritten = re.sub(r"^import (\S+)", lambda m: "import " + build(m[1]), text, flags=re.M)
        if (upstream_module or planar) and module != "Rule54Lean.Stations" and rewritten == text:
            return module
        if planar:
            rewritten = compact_namespace(module, rewritten)
        dst = out / "Variant" / (name + ".lean")
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_text(rewritten)
        changes[name] = "".join(unified_diff(original.splitlines(True), rewritten.splitlines(True),
                                             f"a/{name}.lean", f"b/Variant/{name}.lean"))
        selected["Variant." + module] = dst
        check("Variant/" + name, out, out, env, threads=1)
        return "Variant." + module

    build("UnrestrictedWords")
    build("ShortDetector")
    build("CommonWord")
    if planar:
        build("TuringLogspace")
        (out / "changes.patch").write_text("".join(changes[k] for k in sorted(changes)))
        for module in ("LoaderGrid", "LoaderAlignment", "PlanarLogspace", "PlanarAudit"):
            folder = TEMPLATES if module == "PlanarAudit" else HERE
            selected[module] = folder / f"{module}.lean"
            result = check(module, folder, out, env)
        if "Planar axioms:" not in result:
            raise SystemExit("Missing planar axiom report")
        write_sources(out, program, selected)
        print("Verified a common logspace packet for 335 classes (650 rules), "
              "with linear-area changes in 82 classes (152 rules).")
        return
    if loader:
        build("TuringLogspace")
        selected["LoaderPrinter"] = TEMPLATES / "LoaderPrinter.lean"
        check("LoaderPrinter", TEMPLATES, out, env)
    (out / "changes.patch").write_text("".join(changes[k] for k in sorted(changes)))
    entry = program.capitalize() + "Audit"
    selected[entry] = TEMPLATES / f"{entry}.lean"
    check(entry, TEMPLATES, out, env)
    source = (TEMPLATES / "Audit.lean").read_text()
    marker = "let names := #["
    if source.count(marker) != 1:
        raise RuntimeError("Missing variant audit list")
    extra = ("\n    ``Detector.Unrestricted.batch_literal, ``Detector.Unrestricted.batch_length,"
             "\n    ``Detector.Unrestricted.padded_literal, ``Detector.Unrestricted.target_literal,"
             "\n    ``Detector.Unrestricted.literal_occurrence,")
    if loader:
        extra += ("\n    ``Detector.Loader.middle_linear, ``Detector.Loader.Printable.to_turing,"
                  "\n    ``Detector.Loader.tape_words,")
        if program == "combined":
            extra += ("\n    ``Detector.Combined.emission, ``Detector.Combined.first_signal,"
                      "\n    ``Detector.Combined.offsets, ``Detector.Combined.tape_both,")
        else:
            extra += "\n    ``Detector.Loader.tape_both, ``Detector.Loader.tape_serialized, ``Detector.Loader.tape_eight,"
    selected["Audit"] = out / "Audit.lean"
    selected["Audit"].write_text(f"import {entry}\nimport Variant.CommonWord\n" +
                                 source.replace(marker, marker + extra))
    result = check("Audit", out, out, env)
    if "Variant axioms:" not in result:
        raise SystemExit("Missing variant axiom report")
    write_sources(out, program, selected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", choices=["early", "loader", "combined", "planar"])
    parser.add_argument("--reuse", type=Path, required=True)
    parser.add_argument("--keep", type=Path, help="new directory for generated files")
    parser.add_argument("--compare", type=Path, metavar="DIR",
                        help="check target hashes against the original proofs/ directory "
                             "(loader) or the early build directory (combined)")
    args = parser.parse_args()
    if args.compare and args.program not in {"loader", "combined"}:
        parser.error("--compare applies only to loader and combined")
    if args.keep:
        args.keep.mkdir()
    with (nullcontext(args.keep) if args.keep else tempfile.TemporaryDirectory()) as work:
        replay(args.reuse.resolve(), Path(work).resolve(), args.program)
        if args.compare:
            compare_targets(Path(work), args.compare)
