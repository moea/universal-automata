"""Kernel-check the finite-start simulations and their two state exchanges."""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from dataclasses import dataclass
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
sys.path[:0] = [str(PROJECT), str(PROJECT / "Rule54")]
from Rule54 import check as pinned

MANIFEST = json.loads((HERE / "manifest.json").read_text())
EXCHANGE = {453: 1739, 461: 1227}
ROOTS = ("Examples", "AuditStrong")
SERIAL_ROOTS = ("SerialExample", "SerialAudit")
SERIAL_RESULTS = [f"CA.SerialLine.Planar.{name}"
                  for name in ("even", "even_dual", "any_tick", "any_tick_dual")]
# The zone controller on the same diagonal. Its first hit is polynomial.
ZONE_ROOTS = ("ZoneAudit",)
ZONE_RESULTS = [f"CA.ZoneLine.Planar.{name}"
                for name in ("any_tick", "any_tick_dual", "first_time", "time_bound",
                             "radius_bound", "polynomial_hit", "time_limit", "start_bound")]


def declarations(rule, serial=False, zone=False):
    namespace = "ZoneLine" if zone else "SerialLine" if serial else "Strong"
    tests = ("rule", "anyTick", "polynomial") if zone else ("rule", "anyTick")
    roots = [f"CA.{namespace}.{test}{host}" for test in tests
             for host in (rule, EXCHANGE[rule])]
    if serial or zone:
        roots.append(f"CA.{namespace}.Planar.marker_family")
    return roots


def check_manifest():
    """A missing entry in the published index must never skip a proof."""
    def hosts(serial):
        return [{"rule": rule, "exchange": exchange,
                 "declarations": declarations(rule, serial)}
                for rule, exchange in EXCHANGE.items()]

    if (MANIFEST["hosts"] != hosts(False) or MANIFEST["public_import"] != "StrongPair"
            or MANIFEST["roots"] != list(ROOTS)
            or MANIFEST["serial"]["hosts"] != hosts(True)
            or MANIFEST["serial"]["public_import"] != "SerialPair"
            or MANIFEST["serial"]["roots"] != list(SERIAL_ROOTS)
            or MANIFEST["serial"]["declarations"] != SERIAL_RESULTS
            or MANIFEST["zone"]["hosts"] != [
                {"rule": rule, "exchange": exchange, "declarations": declarations(rule, True, True)}
                for rule, exchange in EXCHANGE.items()]
            or MANIFEST["zone"]["public_import"] != "ZonePair"
            or MANIFEST["zone"]["roots"] != list(ZONE_ROOTS)
            or MANIFEST["zone"]["declarations"] != ZONE_RESULTS):
        raise SystemExit("manifest.json and the finite-start build targets disagree")


@dataclass(frozen=True)
class Module:
    name: str
    source: Path
    output: Path
    base: Path | None = None    # a second build whose modules this one may import

    @property
    def target(self):
        return self.output.joinpath(*self.name.split(".")).with_suffix(".olean")

    def imports(self):
        # The Universal files start with block comments. Read only the header
        # so examples in documentation cannot introduce dependencies.
        depth = 0
        with self.source.open() as f:
            for line in f:
                if depth or line.lstrip().startswith("/-"):
                    depth += line.count("/-") - line.count("-/")
                    continue
                line = line.partition("--")[0].strip()
                if not line:
                    continue
                if not line.startswith("import "):
                    break
                yield from line.split()[1:]


def generate(rule, out):
    """Generate only into the new build. The two proofs share module names."""
    out.mkdir()
    print(f"Generating tables for rule {rule}", flush=True)
    subprocess.run([sys.executable, "-B", HERE / "generate.py", str(rule), out], check=True)
    files = {}
    for folder in (HERE / "Common", HERE / f"Rule{rule}", out):
        for path in folder.glob("*.lean"):
            if path.stem in files:
                raise SystemExit(f"Duplicate source for {path.stem} in rule {rule}")
            files[path.stem] = path
    files["OnePort"] = HERE / "OnePort.lean"
    return files


def source_manifest(rule, serial, graph, out, upstream, zone=False):
    """Record the selected local sources, including generated specializations.

    The zone build lists its own modules. It shares all others with the serial
    build of the same rule."""
    sources = {}
    for module in graph:
        if module.output != out:
            continue
        src = module.source
        path = f"generated/{src.name}" if src.parent == out else str(src.relative_to(HERE))
        sources[module.name] = dict(path=path, imports=list(module.imports()),
                                    sha256=hashlib.sha256(src.read_bytes()).hexdigest())
    layout = "zone" if zone else "serial" if serial else "nine"
    program = f"Strong/{layout}/Rule{rule}"
    info = dict(program=program, rule=rule, exchange=EXCHANGE[rule], layout=layout,
                toolchain=(upstream / "lean-toolchain").read_text().strip(),
                upstream=pinned.REV, upstream_sha256=pinned.DIGEST,
                roots=ZONE_ROOTS if zone else SERIAL_ROOTS if serial else ROOTS,
                declarations=declarations(rule, serial, zone),
                sources=sources)
    payload = (json.dumps(info, indent=2, sort_keys=True) + "\n").encode()
    (out / "sources.json").write_bytes(payload)
    print(f"{program} sources.json SHA-256 {hashlib.sha256(payload).hexdigest()}", flush=True)


def common_modules(one, two):
    """Names with equal sources and equal local imports in two source maps."""
    known = {}

    def same(name):
        if name not in known:
            known[name] = name not in two if name not in one else (
                name in two and one[name].read_bytes() == two[name].read_bytes()
                and all(map(same, Module(name, one[name], HERE).imports())))
        return known[name]

    return {name for name in one if same(name)}


def plan(rules, work, base, reuse, serial=False, designs=("doubling", "zone")):
    """Follow the roots per rule. Share only the imported prerequisite libraries.

    The zone build also shares every module of the serial build of its rule
    that does not depend on the layout."""
    upstream = base / "upstream"
    main = base / "main/.lake/build/lib/lean"
    machine = upstream / ".verify"
    graph = {}

    def visit(name, files, out, shared=(), other=None):
        package = name.split(".")[0]
        if package in ("Lean", "Std", "Init"):
            return None
        if package in ("Universal", "Rule54Lean"):
            folder, dest = (PROJECT, main) if package == "Universal" else (upstream, machine)
            source = folder.joinpath(*name.split(".")).with_suffix(".lean")
            module = Module(name, source, dest)
            if reuse:
                if not module.target.is_file():
                    raise SystemExit(f"Missing retained prerequisite {module.target}")
                return None
        else:
            if name not in files:
                raise SystemExit(f"Missing {name} in {out.name}")
            module = Module(name, files[name], other) if name in shared \
                else Module(name, files[name], out, other)
        if module not in graph:
            graph[module] = []
            for dep in module.imports():
                child = visit(dep, files, out, shared, other)
                if child is not None:
                    graph[module].append(child)
        return module

    for rule in rules:
        out = work / f"Rule{rule}"
        if serial:
            from Serial.build import generate_serial
            files = generate_serial(rule, out)
            roots = SERIAL_ROOTS if "doubling" in designs else ()
        else:
            files = generate(rule, out)
            roots = ROOTS
        for root in roots:
            visit(root, files, out)
        source_manifest(rule, serial, graph, out, upstream)
        if serial and "zone" in designs:
            from Zone.build import generate_zone
            own = work / f"Zone{rule}"
            zone = generate_zone(rule, own)
            shared = common_modules(files, zone)
            zone.update((name, files[name]) for name in shared)
            for root in ZONE_ROOTS:
                visit(root, zone, own, shared, out)
            source_manifest(rule, serial, graph, own, upstream, zone=True)
    return graph, (main, machine)


def check_serial_examples(rule, report):
    """Compute the serial packet positions independently of the Lean decoder."""
    expected = MANIFEST["serial"]
    width = MANIFEST["one_state"]["sample"][0]
    period = expected["period"]
    samples = [(width, period, count) for count in expected["variable_entries"]]
    # Right bit of pair 86 on lane 1, one slot before the first word is written.
    field = 3*86 + 2
    slot = 2*period + 48 + 12*field
    d = 16 + slot*2**176
    x = (6 - 5680)*2**132 - d
    y = (6 + 4560)*2**132 + d - 1
    origin, aim = {453: ((106, -101), (-2, 1)), 461: ((108, 111), (-8, -7))}[rule]
    p = (x + origin[0], y + origin[1])
    t = (x - aim[0], y - aim[1])
    want = f"{samples}\nsome {(field, slot, p, t, False, True, False, True)}".lower()
    if "".join(want.split()) != "".join(report.split()):
        raise SystemExit(f"Unexpected serial evaluation for rule {rule}\nExpected:\n{want}\nGot:\n{report}")


def check_examples(rule, report):
    """Compare the parallel example with the published values in Appendix B."""
    expected = MANIFEST["one_state"]
    samples = [tuple(expected["sample"])] * len(expected["inputs"])
    details = [tuple(row) for row in expected["detail"]]

    # First site of YH in the first differing packet. Compute it from the
    # placement formula independently of the Lean point and list encoders.
    i, j = 86, 9
    s, q = 2**132, 2**176
    d = 16 + (expected["sample"][1] + 3*i)*q
    x = (6*j - 10490)*s - d
    y = (6*j + 9370)*s + d - 1
    origin, aim = {453: ((106, -101), (-2, 1)), 461: ((108, 111), (-8, -7))}[rule]
    reference_site = (x + origin[0], y + origin[1])
    final_site = (x - aim[0], y - aim[1])
    values = (samples, f"some {(i, j, reference_site, False, True)}",
              f"some {(i, j, final_site, False, True)}", expected["variable_entries"], details)
    want = "\n".join(map(str, values)).lower()
    if "".join(want.split()) != "".join(report.split()):
        raise SystemExit(f"Unexpected evaluation for rule {rule}\nExpected:\n{want}\nGot:\n{report}")


def check(module, libraries, env):
    dest = module.output
    module.target.parent.mkdir(parents=True, exist_ok=True)
    search = libraries if dest in libraries else (dest, *libraries)
    if module.base:
        search = (dest, module.base, *libraries)
    root = module.source.parents[module.name.count(".")]
    label = module.name if dest in libraries else f"{dest.name}/{module.name}"
    print(f"Checking {label}", flush=True)
    result = subprocess.run(
        ["lean", "-j1", "-s65536", f"--root={root}", "-o", module.target, module.source],
        cwd=dest, env=dict(env, LEAN_PATH=os.pathsep.join(map(str, search))),
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    report = result.stdout
    if result.returncode or "sorryAx" in report or "declaration uses 'sorry'" in report:
        raise SystemExit(f"Failed {label}\n{report}")
    if module.name == "OptimalAudit":
        if "Resource bounds audited" not in report:
            raise SystemExit(f"Missing resource audit for {label}\n{report}")
        print(f"{label}\n{report}", end="", flush=True)
    if module.name == "SerialExample":
        check_serial_examples(int(dest.name.removeprefix("Rule")), report)
    if module.name == "OneState":
        check_examples(int(dest.name.removeprefix("Rule")), report)
    if module.name == "AuditStrong":
        rule = int(dest.name.removeprefix("Rule"))
        required = ["Encoder axioms #[", "Combined axioms #["]
        required.extend(f"Auditing {name}" for name in declarations(rule))
        if not all(marker in report for marker in required):
            raise SystemExit(f"Incomplete axiom audit for {label}\n{report}")
    if module.name == "SerialAudit":
        rule = int(dest.name.removeprefix("Rule"))
        required = ["Encoder axioms #[", "Combined axioms #[", "Serial audit passed"]
        required.extend(f"Auditing {name}" for name in declarations(rule, True))
        required.extend(f"{name} " for name in SERIAL_RESULTS)
        if not all(marker in report for marker in required):
            raise SystemExit(f"Incomplete serial audit for {label}\n{report}")
    if module.name == "ZoneAudit":
        rule = int(dest.name.removeprefix("Zone"))
        required = ["Encoder axioms #[", "Combined axioms #[", "Zone audit passed"]
        required.extend(f"Auditing {name}" for name in declarations(rule, True, True))
        required.extend(f"{name} " for name in ZONE_RESULTS)
        if not all(marker in report for marker in required):
            raise SystemExit(f"Incomplete zone audit for {label}\n{report}")
    if module.name in ("OneState", "Examples", "AuditStrong", *SERIAL_ROOTS, *ZONE_ROOTS):
        print(f"{label}\n{report}", end="", flush=True)


def replay(graph, jobs, libraries, env):
    """Fill free worker slots as soon as each module's imports are checked."""
    order = TopologicalSorter(graph)
    order.prepare()
    ready = deque()
    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            ready.extend(order.get_ready())
            while ready and len(running) < jobs:
                module = ready.popleft()
                running[pool.submit(check, module, libraries, env)] = module
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                future.result()
                order.done(running.pop(future))


def main():
    check_manifest()
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--source", type=Path, help="offline pinned Rule 54 lean/ directory or archive")
    inputs.add_argument("--reuse", type=Path, help="trust prerequisites from a retained Strong or Rule54 build")
    parser.add_argument("--keep", type=Path, help="write the new build to an unused directory and retain it")
    parser.add_argument("--serial", action="store_true", help="check the one-diagonal installation")
    parser.add_argument("--controller", choices=("doubling", "zone"),
                        help="with --serial, check one controller only (default both)")
    parser.add_argument("--rule", type=int, choices=EXCHANGE, help="check one pair only (default both)")
    parser.add_argument("--jobs", type=int, default=4, help="maximum parallel Lean processes (default 4)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.controller and not args.serial:
        parser.error("--controller requires --serial")
    designs = (args.controller,) if args.controller else ("doubling", "zone")
    if args.keep and args.keep.exists():
        parser.error("--keep requires a new directory")
    if args.reuse and not (args.reuse / "upstream").is_dir():
        parser.error("--reuse requires an existing build with upstream/")
    rules = [args.rule] if args.rule else list(EXCHANGE)
    with tempfile.TemporaryDirectory() as tmp:
        temp = Path(tmp).resolve()
        work = args.keep.resolve() if args.keep else temp
        if args.keep:
            work.mkdir(parents=True)
        base = args.reuse.resolve() if args.reuse else work
        upstream = base / "upstream"
        if args.reuse:
            pinned.verified_sources(upstream, temp)
            print(f"Reusing trusted prerequisites in {base}", flush=True)
        else:
            pinned.prepare(args.source, temp, upstream)
        env = dict(os.environ, ELAN_TOOLCHAIN=(upstream / "lean-toolchain").read_text().strip())
        subprocess.run(["lean", "--version"], env=env, check=True)
        graph, libraries = plan(rules, work, base, bool(args.reuse), args.serial, designs)
        replay(graph, args.jobs, libraries, env)
        for rule in rules:
            design = "single-diagonal" if args.serial else "nine-diagonal"
            if args.serial and "zone" in designs:
                print(f"Verified the zone controller and its polynomial first hit for {rule} and {EXCHANGE[rule]}.")
            if args.serial and "doubling" not in designs:
                continue
            print(f"Verified {design} finite-start simulations and axiom audits for {rule} and {EXCHANGE[rule]}.")


if __name__ == "__main__":
    main()
