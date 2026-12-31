"""Check the Rule 54 certificates and the full lower bound in one Lean environment."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
import urllib.request
from Circuits.generate import generate
from kernel import replay

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
REV = "2be37e794e10230edf76c3546af7b595976b7c4c"
DIGEST = "9ccb93e7bd452aa1ceb53b490acb8c29633698625da544534e498d00c7a8a34a"
LOCAL = """Strip54 TagDetector QueueDetector Halting Probe Orbit Program Offsets Result
Transit RouteAudit Amplitudes ReadPhase Normaliser ProbeFacts Physical Complete Periodic Cone Window PairTile Pairs
StationLookup FreePhase FreeProgram FreeSamples FreeClock FreeAlign FreeWord Unrestricted
ShortSamples ShortTables ShortFlights ShortDetector
Logspace LogspaceLoader LogspaceSchedule LogspaceSignal LogspaceSize LogspacePascal LogspacePhase EarlyRules EarlyMarker
CatalogueSize Observation Instance Reduction CookTransfer
AlarmMachine AlarmTarget IntrinsicAlarm UnrestrictedIntrinsic FourCells
LogspacePrinter PrintLayout LogspaceRegisters LogspacePrimitives LogspaceExecution LogspaceControl
LogspaceBits LogspaceCounting LogspaceWriters LogspaceCompile LogspaceLower
Turing TuringProgram TuringControl TuringTracks TuringCmd TuringExpr TuringSim
TuringArith TuringInput TuringRound TuringLiterals TuringCompile TuringLogspace TuringLower TuringTests
LogspaceMachine
QueueTransfer PlanarSource PlanarGrid UnrestrictedWords LiteralWord ShortLiteral BankModel CommonWord Band BandTables BandOrbit BandTransfer
Staggered StaggeredPairs StaggeredCodes Direct54 Climb54 TowerTransfer
DirectOccurrenceCheck DirectOccurrence UnrestrictedDirect
CircuitOccurrence CircuitMasks CircuitCoverage CircuitWire CircuitStripe CircuitStamp SparsePattern
Direct110 Unrestricted110 Shield ShieldTransfer""".split()
OCCURRENCE = """MixedDirect WindowStamp SparseModel SparseCheck SparseBandView SparseBand SquareTest
SparseOccurrence SparseTables SparseCatalogue UnrestrictedCensus UnrestrictedCount
SparseCount CircuitPictures CircuitRectangles CircuitCatalogue CircuitSquare
ObserverCounts PlanarRows PlanarPacket AlarmGrid AlarmPrinter InstanceBinary InstancePrinter
AlarmRectangles AlarmRectanglePrinter
GridAutomaton TiledSections AffineRules AffineAutomaton AffineDecision
WalkRules WalkAutomaton ShortRules ShortDecision
FrozenRules FrozenAutomaton FrozenDecision WalkDecision""".split()
FILES = re.compile(
    r"(?:(?:Rule54Lean/)?\w+\.lean|BulkData/\w+\.txt|lake-manifest\.json|"
    r"lakefile\.toml|lean-toolchain|tools/(?:check|verify|native_check)\.py)"
)


def sources(source, temp):
    """Read only the files used for verification. No prebuilt objects."""
    if source and source.is_dir():
        return {p.relative_to(source).as_posix(): p.read_bytes()
                for folder in ("", "Rule54Lean", "BulkData", "tools")
                for p in (source / folder).iterdir()
                if FILES.fullmatch(p.relative_to(source).as_posix())}
    if source is None:
        url = f"https://codeload.github.com/SpectralOP/rule54/tar.gz/{REV}"
        source = temp / "source.tar.gz"
        urllib.request.urlretrieve(url, source)
    prefix = f"rule54-{REV}/lean/"
    files = {}
    with tarfile.open(source, "r:gz") as archive:
        for member in archive:
            if not member.isfile() or not member.name.startswith(prefix):
                continue
            name = member.name[len(prefix):]
            if FILES.fullmatch(name):
                files[name] = archive.extractfile(member).read()
    return files


def verified_sources(source, temp):
    files = sources(source, temp)
    digest = hashlib.sha256()
    for name, data in sorted(files.items()):
        digest.update(name.encode() + b"\0" + data + b"\0")
    if digest.hexdigest() != DIGEST:
        raise SystemExit(f"Unexpected upstream files. Check revision {REV}.")
    print(f"Verified {len(files)} pinned files ({REV})", flush=True)
    return files


def prepare(source, temp, upstream):
    for name, data in verified_sources(source, temp).items():
        dst = upstream / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)


def write_sources(out, program, selected):
    """Record the exact local Lean inputs, including generated sources.

    The pinned upstream is checked separately. Use Lean module names so
    different working directories give the same manifest.
    """
    modules = {name: hashlib.sha256(path.read_bytes()).hexdigest()
               for name, path in selected.items()}
    data = {"program": program, "upstream": REV, "upstream_sha256": DIGEST,
            "module_sha256": modules}
    payload = (json.dumps(data, sort_keys=True, indent=2) + "\n").encode()
    (out / "sources.json").write_bytes(payload)
    print(f"{program} sources.json SHA-256 {hashlib.sha256(payload).hexdigest()}")


def check(module, folder, out, env, threads=2):
    print(f"Checking {module}", flush=True)
    result = subprocess.run(
        ["lean", f"-j{threads}", "-s", "262144", "-o", str(out / f"{module}.olean"),
         f"{module}.lean"], cwd=folder, env=env, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
        raise SystemExit(f"Admitted proof in {module}")
    return result.stdout


def check_circuits(out, env, jobs, occurrence=False):
    """Regenerate the local witnesses even when reusing an upstream build."""
    print("Generating Rule 54 towers (rule W H G d px v L)", flush=True)
    files = generate(out / "Circuits")
    selected = {f"Circuits.{p.stem}": p for p in files}

    def compile_tower(path):
        module = path.relative_to(out).with_suffix("").as_posix()
        check(module, out, out, env, threads=1)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        order = sorted(files, key=lambda p: -p.stat().st_size)
        list(pool.map(compile_tower, order))
        if occurrence:
            # Masks are untrusted candidates. The generated modules prove
            # alignment, coverage of the actual films and the readout in Lean.
            witnesses = out / "WireOccurrence"
            script = PROJECT.parent / "data" / "check_circuit_occurrence.py"
            subprocess.run(["python3", "-B", str(script), "--wire-proofs", str(witnesses)], check=True)
            wire_files = [witnesses / path.name for path in order]
            list(pool.map(compile_tower, wire_files))
            selected.update({f"WireOccurrence.{p.stem}": p for p in wire_files})
    return selected


def build_main(folder, env):
    """Build the main dependencies with the upstream kernel, independently of 4.37 oleans."""
    folder.mkdir(exist_ok=True)
    for name in ("lakefile.toml", "TheoremA.lean", "Theorem252.lean", "Theorem453.lean",
                 "Theorem461.lean"):
        shutil.copyfile(PROJECT / name, folder / name)
    shutil.copytree(PROJECT / "Theorem252", folder / "Theorem252", dirs_exist_ok=True)
    modules = folder / "Universal"
    # The lower bound now uses separate Rule 54 circuits for every host of D.
    shutil.copytree(PROJECT / "Universal", modules, dirs_exist_ok=True,
                    ignore=shutil.ignore_patterns("D"))
    shutil.copyfile(HERE / "Legacy.lean", modules / "Legacy.lean")
    # Only add an import. All definitions and proofs are checked in full.
    for name in ("Street.lean", "Blocks.lean"):
        path = modules / name
        path.write_text("import Universal.Legacy\n" + path.read_text())
    subprocess.run(["lake", "build", "TheoremA", "Universal.Stripe81.Two", "Universal.Freezing"],
                   cwd=folder, env=env, check=True)
    return folder / ".lake/build/lib/lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", type=Path,
                        help="upstream lean/ directory or pinned GitHub tar.gz")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--occurrence", action="store_true",
                        help="also replay the 25 additional wire proofs and unrestricted census")
    parser.add_argument("--native", action="store_true",
                        help="use the original upstream native verifier instead of kernel replay")
    cache = parser.add_mutually_exclusive_group()
    cache.add_argument("--keep", type=Path, help="build into a new directory and retain it")
    cache.add_argument("--reuse", type=Path,
                       help="trust a retained kernel build and recheck local modules and axioms")
    args = parser.parse_args()
    if args.reuse and (args.native or args.source):
        parser.error("--reuse takes its upstream kernel build from the specified directory")
    if args.keep and args.keep.exists():
        parser.error("--keep requires a new directory")
    if args.reuse and not args.reuse.is_dir():
        parser.error("--reuse requires an existing directory")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    # The direct simulation checks also compare the distributed CSV and Lean data.
    for script in ("check_codes.py", "staggered.py", "aliases.py", "finite_changes.py"):
        subprocess.run(["python3", "-B", str(HERE / script)], check=True)
    # Verify the strip embedding in the paper's own environment as well.
    paper = dict(os.environ, ELAN_TOOLCHAIN=(PROJECT / "lean-toolchain").read_text().strip())
    subprocess.run(["lake", "build", "Universal.Bend", "Universal.Catalogue"], cwd=PROJECT, env=paper, check=True)
    subprocess.run(["lake", "env", "lean", str(HERE / "Strip54.lean")],
                   cwd=PROJECT, env=paper, check=True)
    retained = args.keep or args.reuse
    with (nullcontext(retained) if retained else tempfile.TemporaryDirectory()) as tmp:
        temp = Path(tmp).resolve()
        if args.keep:
            temp.mkdir(parents=True)
        upstream = temp / "upstream"
        if args.reuse:
            # Source checks detect stale builds. The retained oleans themselves are trusted.
            verified_sources(upstream, temp)
            certificate = temp / "proofs/replay"
            if not (certificate / "Rule54WeakUniversality.olean").is_file():
                parser.error("missing retained kernel certificate")
            for module in replay.MODULES:
                name = f"{module}.lean"
                if (certificate / name).read_bytes() != (HERE / "kernel" / name).read_bytes():
                    parser.error(f"{name} changed, rebuild the kernel certificate")
            print(f"Reusing trusted kernel build in {temp}", flush=True)
        else:
            prepare(args.source, temp, upstream)
        env = dict(os.environ, ELAN_TOOLCHAIN=(upstream / "lean-toolchain").read_text().strip())
        env.pop("LEAN_PATH", None)
        out = temp / "proofs"
        out.mkdir(exist_ok=bool(args.reuse))
        main_lib = build_main(temp / "main", env)
        if args.reuse:
            finish(out, certificate, upstream, main_lib, env, args.jobs, occurrence=args.occurrence)
            return
        if args.native:
            subprocess.run(["python3", "tools/verify.py", "--jobs", str(args.jobs)],
                           cwd=upstream, env=env, check=True)
            certificate = upstream / ".lake/build/lib/lean"
        else:
            subprocess.run(["python3", "tools/check.py", "--jobs", str(args.jobs), "Rule54Lean"],
                           cwd=upstream, env=env, check=True)
            certificate = replay.run(upstream, out, args.jobs, env)
        finish(out, certificate, upstream, main_lib, env, args.jobs, args.native, args.occurrence)


def audit(out, env, occurrence):
    """Check declarations from the kernel build, including the inherited
    NativeReplay.all_collisions name. kernel/replay.py generates Rule54Native
    as a wrapper around KernelReplay.all_collisions. Only the optional
    --native build uses the original verifier, and it skips this audit.
    """
    folder = HERE / "kernel"
    if occurrence:
        # Share the expensive dependency traversal with the paper audit.
        source = (folder / "Audit.lean").read_text()
        marker = "let names := #["
        if source.count(marker) != 1:
            raise RuntimeError("Cannot extend the axiom audit")
        extra = ("\n    ``CA.Affine.affine, ``CA.Affine.propagates, ``CA.Affine.section_iter,"
                 "\n    ``CA.Affine.read_tame, ``CA.Affine.unpack_pack, ``CA.Affine.cells_eq,"
                 "\n    ``CA.Affine.finite_states, ``CA.Affine.digits_cover, ``CA.Affine.automatic,"
                 "\n    ``CA.GridCarry.acceptsNFA_iff, ``CA.GridCarry.acceptsGrid_iff, ``CA.Affine.rectangles_iff,"
                 "\n    ``CA.Affine.source_decider, ``CA.Affine.not_weak,"
                 "\n    ``CA.Affine.classification, ``CA.Affine.decisions,"
                 "\n    ``CA.Walk.spreading_iff, ``CA.Walk.frontier, ``CA.Walk.nextBank_iff,"
                 "\n    ``CA.Short.numbering, ``CA.Short.idempotent, ``CA.Short.orbit,"
                 "\n    ``CA.Short.search_iff, ``CA.Short.rectangles_iff,"
                 "\n    ``CA.Frozen.propagation, ``CA.Frozen.reached_iff, ``CA.Frozen.colour,"
                 "\n    ``CA.Frozen.advance_iff, ``CA.Frozen.rectangles_iff, ``CA.Walk.additional,"
                 "\n    ``CA.Walk.classification, ``CA.Walk.tiled_decisions, ``CA.Walk.uniform_decisions,"
                 "\n    ``CA.Walk.not_weak,"
                 "\n    ``CA.Weak.unrestricted_census, ``CA.Weak.unrestricted_bound,"
                 " ``CA.Weak.unrestricted_lower_bound,"
                 "\n    ``CA.Weak.CircuitOccurrence.Wire.single_block, ``CA.Weak.CircuitOccurrence.Wire.uniformPictures,"
                 "\n    ``CA.Weak.CircuitOccurrence.Stripe81.single_block, ``CA.Weak.CircuitOccurrence.Stripe81.uniformPictures,"
                 "\n    ``CA.Weak.CircuitOccurrence.word_rectangle, ``CA.Weak.CircuitOccurrence.wordReads,"
                 "\n    ``CA.Weak.CircuitOccurrence.WordReads.flip, ``CA.Weak.CircuitOccurrence.PatternTransfer.sparse,"
                 "\n    ``CA.Weak.CircuitOccurrence.PatternTransfer.flip, ``CA.Weak.CircuitOccurrence.cataloguePatterns,"
                 "\n    ``CA.Weak.MixedDirect.subsets, ``CA.Weak.MixedDirect.mixed_bound, ``CA.Weak.MixedDirect.all_bound,"
                 "\n    ``CA.Weak.Occurrence.Sparse.transfer, ``CA.Weak.Occurrence.Sparse.catalogue,"
                 "\n    ``CA.Weak.Occurrence.Sparse.splice_models, ``CA.Weak.Occurrence.Sparse.seam_models,"
                 "\n    ``CA.Weak.Occurrence.Sparse.band_models,"
                 "\n    ``CA.Weak.Occurrence.Sparse.allPeriodic, ``CA.Weak.Occurrence.Sparse.histogram, ``CA.Weak.Occurrence.Sparse.catalogueExact,"
                 "\n    ``CA.Weak.sparse_direct_bound, ``CA.Weak.sparse_bound, ``CA.Weak.sparse_finite_bound,"
                 "\n    ``CA.Weak.PlanarRows.direct, ``CA.Weak.PlanarRows.circuits, ``CA.Weak.PlanarRows.exteriorCounts,"
                 "\n    ``CA.Weak.PlanarRows.direct_filled, ``CA.Weak.PlanarRows.circuits_filled,"
                 "\n    ``CA.Weak.ObserverCounts.cumulative, ``CA.Weak.ObserverCounts.unique,"
                 "\n    ``CA.Weak.ObserverCounts.shortened, ``CA.Weak.ObserverCounts.above_ten, ``CA.Weak.ObserverCounts.ten_counts,"
                 "\n    ``CA.Weak.FourCells.four_filled,"
                 "\n    ``CA.Weak.InstanceBinary.decode_iff, ``CA.Weak.InstanceBinary.encode_injective,"
                 "\n    ``CA.Weak.InstanceBinary.read_encode, ``CA.Weak.InstanceBinary.read_halts,"
                 "\n    ``CA.Weak.InstanceBinary.printed, ``CA.Weak.InstanceBinary.generates_instance,"
                 "\n    ``CA.Weak.Rectangles.intrinsic, ``CA.Weak.Rectangles.Strip.represents,"
                 "\n    ``CA.Weak.FourCells.both, ``CA.Weak.FourCells.printed, ``CA.Weak.FourCells.input_exterior,")
        imports = ("import MixedDirect\nimport SparseCount\nimport CircuitCatalogue\nimport ObserverCounts\nimport PlanarRows\n"
                   "import AlarmRectanglePrinter\nimport WalkDecision\n")
        (out / "Audit.lean").write_text(imports + source.replace(marker, marker + extra))
        folder = out
    report = check("Audit", folder, out, env)
    if "Combined axioms:" not in report:
        raise SystemExit("Missing final kernel axiom report")
    print("Joint axiom audit passed. Only standard axioms occur in the reported theorems.")


def finish(out, certificate, upstream, main_lib, env, jobs, native=False, occurrence=False):
    """Check the paper's rule definitions, the fixed-grid results and their dependencies."""
    env["LEAN_PATH"] = os.pathsep.join(map(str, (main_lib, out, certificate, upstream / ".verify")))
    selected = {}
    for module in LOCAL:
        folder = HERE
        if not native and module in ("Complete", "Periodic", "Pairs"):
            folder = out
            source = (HERE / f"{module}.lean").read_text()
            (out / f"{module}.lean").write_text(replay.defer_reports(source))
        selected[module] = folder / f"{module}.lean"
        check(module, folder, out, env)
    selected.update(check_circuits(out, env, jobs, occurrence))
    # The confinement decider reuses the counting argument from the finite-start paper.
    common = PROJECT / "Strong" / "Common"
    selected["FiniteRepeat"] = common / "FiniteRepeat.lean"
    check("FiniteRepeat", common, out, env)
    for module in ("LowerBound", "Counts", "Box", "BandCount", "Diamond", "UniversalCount",
                   "GridCarry", "FiniteOrbit", "GridDecision"):
        selected[module] = HERE / f"{module}.lean"
        check(module, HERE, out, env)
    if occurrence:
        for module in OCCURRENCE:
            selected[module] = HERE / f"{module}.lean"
            check(module, HERE, out, env)
    if not native:
        audit(out, env, occurrence)
        selected["Audit"] = (out if occurrence else HERE / "kernel") / "Audit.lean"
    write_sources(out, "original", selected)
    print("Verified finite-cone search and affine-grid decision for 804 classes (1576 rules).")
    if occurrence:
        print("Verified whole-row recovery and mixed sparse, rectangle and square tests in 26 circuit classes.")
        print("Verified grid decision on tiled rectangles for 26 classes (46 rules).")
        print("Verified grid decision on finite changes to uniform planes for 809 classes (1584 rules).")
        print("Verified one probe per site for mixed queries in 236 direct classes (470 rules),")
        print("including 88 classes (176 rules) covering monochromatic queries too.")
        print("Verified at most 10 cells for all 296 direct classes and 334 classes (648 rules) overall.")
        print("Verified unrestricted occurrence with at most 12 cells in 335 classes (650 rules).")
        print("The same test permits a fixed exterior in 82 classes (152 rules).")
        print("Run variants.py planar with this build for the common logspace encoder.")
        print("Assuming Cook, a 28 by 9 rectangle adds the 336th class (652 rules).")
    print("Verified the intrinsic alarm and the Cook-conditional 28 by 9 pattern.")
    print("Verified both printer bounds on a single work tape. Run variants.py loader for the alternate physical orbit.")
    print("Verified fixed-grid halting for Rule 54.")
    print("Verified unrestricted halting for Rule 54 with eight bits, with 19 bits and with a contiguous word.")
    print("Verified unrestricted pattern occurrence in the 296 direct classes and their exchanges.")
    print("Verified 296 direct Rule 54 classes (572 numbered rules), including 167 staggered.")
    print("Verified 26 further Rule 54 classes via circuits, including 81/1887.")
    print("Verified 322 classes (624 numbered rules) from direct codes and circuits alone.")
    print("Verified 32 band constructions and the finite-change count of 82 classes (152 rules).")
    print("Verified confinement for 804 classes (1576 numbered rules), including 49 of 335 and 42 of 82.")
    print("Verified 335 classes (650 numbered rules) without Cook.")
    print("Verified 336 classes (652 numbered rules) assuming CA.Weak.Cook.")


if __name__ == "__main__":
    main()
