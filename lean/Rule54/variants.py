"""Replay an alternate Rule 54 compiler in a separate Lean environment.

Use a trusted kernel cache from check.py --keep. We rebuild the dependency
closure of Stations under distinct module names. No cache file is modified.
The final theorem is about elementary Rule 54, with the original source,
a different cyclic program, and (for the loader) a different seed.
Use --keep to inspect the generated sources and changes.patch.
The planar replay uses a check.py --occurrence build. It imports the
original census and the compact bank in the same kernel environment.
The programs early, combined and combined2 change one production. Given the
certificates of interior/replay.py (--interior), their replays also prove
that a word of 304 cells occurs if and only if the machine halts.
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
from typing import NamedTuple

from check import HERE, check, verified_sources, write_sources
from interior import replay as certificates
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
RULES.update(ReadPhase=2, Physical=1, TerminalReads=2, TerminalOrbit=3)


class Bank(NamedTuple):
    """Parameters checked against the corresponding Lean BankModel.Choice."""
    compact: bool
    short: bool
    dependency: str
    rules: str


BANKS = {
    "early": Bank(False, True, "EarlyRules", "SourceMachine.earlyRules"),
    "loader": Bank(True, False, "LogspaceSchedule", "Detector.Loader.rules"),
    "combined": Bank(True, True, "CombinedRules", "Detector.Combined.rules"),
    # Both counters are loaded from binary digits. The replay keeps the module
    # names of the loader and takes four of them from the templates below.
    "loader2": Bank(True, False, "LogspaceSchedule", "Detector.Loader.rules"),
    "combined2": Bank(True, True, "CombinedRules", "Detector.Combined.rules"),
}

# Sources that replace a module of the same name in one replay.
OVERRIDES = {"loader2": {
    "LogspaceLoader": "TwoLoader.lean", "LogspaceSchedule": "TwoSchedule.lean",
    "LogspaceSize": "TwoSize.lean", "LogspaceCompile": "TwoCompile.lean"}}
OVERRIDES["combined2"] = OVERRIDES["loader2"]
# The bank model has one compact seed. Each replay supplies its own.
CHOICE = {"loader2": "loader", "combined2": "combined"}
PRINTER = {"loader2": "TwoPrinter", "combined2": "TwoPrinter"}

# Only these modules specialise proofs to a numeric slot. Match the slot
# itself, independent of how it is cast, negated or used in a coordinate.
SLOT_USES = dict(FreeProgram=3, FreeAlign=2, FreeSamples=1, FreeWord=4, ShortDetector=2)
OFFSET_USES = dict(FreeWord=2, FreeSamples=2, ShortSamples=1, ShortDetector=4)


def adapt(module, text, program):
    bank = BANKS[program]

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
             f"abbrev profile : BankModel.Choice := .{CHOICE.get(program, program)}")
    if program in OVERRIDES and module == "LogspaceSignal":
        # Both tape rays must fit the common stream width.
        edit("(hw : (UniversalCheckpoint.initialTape M z).right.length ≤ 2^m)",
             "(hw : Fits (UniversalCheckpoint.initialTape M z) m)", 2)
    if module == "QueueTransfer":
        # The prefix reconstructs the row from three explicit words.
        edit("import Pairs\nimport Universal.Plane\n", "")
        edit("Detector CA.Strip54", "Detector")
    if module == "Rule54Lean.Stations":
        text = f"import {bank.dependency}\n" + text
        if bank.compact:
            edit("def seed (s :", "def seed (_s :")
            edit("Weighted.encode (SourceMachine.initial s t)",
                 "Detector.Loader.compact t (Detector.Loader.width t)")
    if module in RULES:
        edit("SourceMachine.codedRules", bank.rules, RULES[module])
    if module == "Orbit":
        edit("Weighted.run codedRules", "Weighted.run " + bank.rules.removeprefix("SourceMachine."))
    if bank.compact and bank.short and module == "EarlyMarker":
        edit("import EarlyRules", "import " + bank.dependency)
        edit("emit earlyRules", "emit " + bank.rules.removeprefix("Detector."))
    if bank.compact:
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
            if bank.short:
                proof = "Loader.Signal.halting_iff M z _ (Loader.width_spec _)"
                edit(proof, f"({proof}).trans (Combined.first_signal _).symm")
        if module in {"Unrestricted", "ShortDetector"}:
            edit("halting_iff, Stations.bit, ←compiled", "loaded_iff, Stations.bit",
                 2 if module == "Unrestricted" else 1)
    elif module in {"Result", "Complete", "Unrestricted", "ShortDetector"}:
        edit("halting_iff", "EarlyMarker.halting", 2 if module == "Unrestricted" else 1)
    if bank.short:
        if module == "FreePhase":
            text = (TEMPLATES / "EarlyPhase.lean").read_text()
        if module in SLOT_USES:
            text, uses = re.subn(r"\b106009\b", "2049", text)
            if uses != SLOT_USES[module]:
                raise ValueError(f"{module}: expected {SLOT_USES[module]} marker slots, got {uses}")
        if module in OFFSET_USES:
            edit("reach+9", "reach+8", OFFSET_USES[module])
        # The earlier marker reads the high bit of the same digit.
        if module == "FreeProgram":
            edit("bit9 (Layout.leftWord", "bit8 (Layout.leftWord")
        if module in {"FreeWord", "FreeSamples"}:
            edit("reach+2)).getLsbD 2", "reach+2)).getLsbD 3", 2 if module == "FreeWord" else 1)
        if module == "FreeSamples":
            edit("(pos _ _).1,show 4*(q-reach+2)+1", "(pos _ _).2.2,show 4*(q-reach+2)")
        if module == "ShortDetector":
            edit("reach+8)%4 = 1", "reach+8)%4 = 0")
        if module == "Unrestricted":
            edit("length : Nat := 7114177158185\n", "length : Nat := 137539656746\n")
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


def halting_word(program, build, selected, out, env):
    """Prove the word of 304 cells for a program with the changed production.
    Return the names for the audit."""
    build("TerminalHalting")
    build("SingleCompact" if BANKS[program].compact else "SingleDirect")
    entry = "Terminal" + program.capitalize()
    selected[entry] = TEMPLATES / f"{entry}.lean"
    check(entry, TEMPLATES, out, env)
    names = ("``Detector.Terminal.transport", "``Detector.Terminal.writing",
             "``Detector.Terminal.subtract_word", "``Detector.Terminal.low_none",
             "``Detector.Terminal.high_once", "``Detector.Terminal.high_occurs",
             "``Detector.Terminal.marked", "``Detector.Terminal.decides")
    if BANKS[program].compact:
        names += ("``Detector.Loader.Signal.single", "``Detector.Loader.tape_fixed",
                  "``Detector.Combined.tape_word", "``Detector.Combined.prefixes")
    else:
        names += ("``Detector.EarlyMarker.halting", "``Detector.EarlyMarker.single",
                  "``Detector.Early.word")
    return entry, names


def replay(cache, out, program, interior=None):
    planar = program == "planar"
    profile = "loader" if planar else program
    loader = BANKS[profile].compact
    upstream = cache / "upstream"
    verified_sources(upstream, out)
    paths = (out, cache / "main/.lake/build/lib/lean", cache / "proofs/replay", upstream / ".verify")
    if interior:
        certificates.same_sources(interior)
        paths += (interior,)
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
        if module in {"Instance", "LiteralWord", "ShortLiteral", "TerminalWord"}:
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
        if module in OVERRIDES.get(profile, {}):
            src = TEMPLATES / OVERRIDES[profile][module]
        if not src.is_file():
            return module
        original = src.read_text()
        text = adapt(module, original, profile)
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
        printer = PRINTER.get(program, "LoaderPrinter")
        selected[printer] = TEMPLATES / f"{printer}.lean"
        check(printer, TEMPLATES, out, env)
    (out / "changes.patch").write_text("".join(changes[k] for k in sorted(changes)))
    entry = program.capitalize() + "Audit"
    if (TEMPLATES / f"{entry}.lean").is_file():
        selected[entry] = TEMPLATES / f"{entry}.lean"
        check(entry, TEMPLATES, out, env)
        imports, names = [entry], ()
    else:
        imports, names = [PRINTER[program]], ()
    if interior:
        entry, names = halting_word(program, build, selected, out, env)
        imports.append(entry)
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
        if program == "combined2":
            extra += "\n    ``Detector.Loader.middle_exact,"
        elif program == "combined":
            extra += ("\n    ``Detector.Combined.emission, ``Detector.Combined.first_signal,"
                      "\n    ``Detector.Combined.offsets, ``Detector.Combined.tape_both,")
        else:
            extra += "\n    ``Detector.Loader.tape_both, ``Detector.Loader.tape_serialized, ``Detector.Loader.tape_eight,"
        if program == "loader2":
            extra += "\n    ``Detector.Loader.middle_exact,"
    extra += "".join(f"\n    {name}," for name in names)
    selected["Audit"] = out / "Audit.lean"
    selected["Audit"].write_text("".join(f"import {m}\n" for m in imports) +
                                 "import Variant.CommonWord\n" +
                                 source.replace(marker, marker + extra))
    result = check("Audit", out, out, env)
    if "Variant axioms:" not in result:
        raise SystemExit("Missing variant axiom report")
    write_sources(out, program, selected)
    if interior:
        print(f"Verified the halting word of 304 cells for the program {program}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", choices=["early", "loader", "combined", "planar", "loader2", "combined2"])
    parser.add_argument("--reuse", type=Path, required=True)
    parser.add_argument("--keep", type=Path, help="new directory for generated files")
    parser.add_argument("--compare", type=Path, metavar="DIR",
                        help="check target hashes against the original proofs/ directory "
                             "(loader) or the early build directory (combined)")
    parser.add_argument("--interior", type=Path, metavar="DIR",
                        help="build of interior/replay.py, for the halting word of 304 cells "
                             "(early, combined, combined2)")
    args = parser.parse_args()
    if args.interior and not BANKS.get(args.program, BANKS["loader"]).short:
        parser.error("--interior applies only to early, combined and combined2")
    if args.program == "combined2" and not args.interior:
        parser.error("combined2 requires --interior")
    if args.compare and args.program not in {"loader", "combined", "loader2"}:
        parser.error("--compare applies only to loader, loader2 and combined")
    if args.keep:
        args.keep.mkdir()
    with (nullcontext(args.keep) if args.keep else tempfile.TemporaryDirectory()) as work:
        replay(args.reuse.resolve(), Path(work).resolve(), args.program,
               args.interior and args.interior.resolve())
        if args.compare:
            compare_targets(Path(work), args.compare)
