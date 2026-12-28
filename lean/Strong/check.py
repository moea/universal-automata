"""Kernel-check the finite-start simulations and their two state exchanges."""

import argparse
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


def check_manifest():
    """A missing entry in the published index must never skip a proof."""
    hosts = [
        {"rule": rule, "exchange": exchange,
         "declarations": [f"CA.Strong.rule{rule}", f"CA.Strong.rule{exchange}"]}
        for rule, exchange in EXCHANGE.items()
    ]
    if (MANIFEST["hosts"] != hosts or MANIFEST["public_import"] != "StrongPair"
            or MANIFEST["roots"] != list(ROOTS)):
        raise SystemExit("manifest.json and the finite-start build targets disagree")


@dataclass(frozen=True)
class Module:
    name: str
    source: Path
    output: Path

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


def plan(rules, work, base, reuse):
    """Follow both roots per rule. Share only the imported prerequisite libraries."""
    upstream = base / "upstream"
    main = base / "main/.lake/build/lib/lean"
    machine = upstream / ".verify"
    graph = {}

    def visit(name, files, out):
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
            module = Module(name, files[name], out)
        if module not in graph:
            graph[module] = []
            for dep in module.imports():
                child = visit(dep, files, out)
                if child is not None:
                    graph[module].append(child)
        return module

    for rule in rules:
        out = work / f"Rule{rule}"
        files = generate(rule, out)
        for root in ROOTS:
            visit(root, files, out)
    return graph, (main, machine)


def check_examples(label, report):
    """Compare the printed evaluations to the figures in section 7."""
    expected = MANIFEST["one_state"]
    samples = [tuple(expected["sample"])] * len(expected["inputs"])
    details = [tuple(row) for row in expected["detail"]]
    compact = "".join(report.split())
    for value in (samples, expected["variable_entries"], details):
        if "".join(str(value).lower().split()) not in compact:
            raise SystemExit(f"Unexpected evaluation for {label}, expected {value}\n{report}")


def check(module, libraries, env):
    dest = module.output
    module.target.parent.mkdir(parents=True, exist_ok=True)
    search = libraries if dest in libraries else (dest, *libraries)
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
    if module.name == "OneState":
        check_examples(label, report)
    if module.name == "AuditStrong":
        rule = int(dest.name.removeprefix("Rule"))
        required = ("Encoder axioms #[", "Combined axioms #[", f"Auditing CA.Strong.rule{rule}",
                    f"Auditing CA.Strong.rule{EXCHANGE[rule]}")
        if not all(marker in report for marker in required):
            raise SystemExit(f"Incomplete axiom audit for {label}\n{report}")
    if module.name in ("OneState", "Examples", "AuditStrong"):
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
    parser.add_argument("--rule", type=int, choices=EXCHANGE, help="check one pair only (default both)")
    parser.add_argument("--jobs", type=int, default=4, help="maximum parallel Lean processes (default 4)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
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
        graph, libraries = plan(rules, work, base, bool(args.reuse))
        replay(graph, args.jobs, libraries, env)
        for rule in rules:
            print(f"Verified finite-start simulations and axiom audits for {rule} and {EXCHANGE[rule]}.")


if __name__ == "__main__":
    main()
