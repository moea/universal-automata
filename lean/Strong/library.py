"""Build a single importable Lean 4.23 library for all four installations.

Each component is a normal Lean module. Its shared imports are ordinary
.oleans. Link.lean sends the private proof dependencies to the kernel under
fresh names. The resulting library is independent of the four build trees.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import check

HERE = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def components(nine, serial, toolchain):
    """Validate the same four source selections as check.py."""
    for layout, base in (("nine", nine), ("serial", serial)):
        for rule in check.EXCHANGE:
            folder = base / f"Rule{rule}"
            manifest = folder / "sources.json"
            data = json.loads(manifest.read_text())
            expected = dict(layout=layout, rule=rule, exchange=check.EXCHANGE[rule],
                            toolchain=toolchain, upstream=check.pinned.REV,
                            upstream_sha256=check.pinned.DIGEST,
                            declarations=check.declarations(rule, layout == "serial"))
            if any(data[k] != v for k, v in expected.items()):
                raise ValueError(f"Wrong build in {folder}")
            for name, item in data["sources"].items():
                path = Path(item["path"])
                src = folder / path.name if path.parent == Path("generated") else HERE / path
                if src.name != name + ".lean" or digest(src) != item["sha256"]:
                    raise ValueError(f"Stale source for {name} in {folder}")
                if list(check.Module(name, src, folder).imports()) != item["imports"]:
                    raise ValueError(f"Wrong imports for {name} in {folder}")
                if not (folder / (name + ".olean")).is_file():
                    raise ValueError(f"Incomplete build in {folder}, missing {name}")
            yield f"{layout.capitalize()}{rule}", (folder, data)


def common_modules(inputs):
    """Equal source alone is insufficient when an import resolves differently."""
    tables = [data["sources"] for _, data in inputs.values()]
    local = set.union(*(set(t) for t in tables))
    shared = set.intersection(*(set(t) for t in tables))
    shared = {n for n in shared if len({t[n]["sha256"] for t in tables}) == 1}
    while changed := {n for n in shared if (set(tables[0][n]["imports"]) & local) - shared}:
        shared -= changed
    return shared


def component_source(name, data, shared):
    imports, private = set(), set()
    sources = data["sources"]

    def visit(m):
        if m in shared or m not in sources:
            imports.add(m)
        elif m not in private:
            private.add(m)
            for dep in sources[m]["imports"]:
                visit(dep)

    visit("SerialPair" if data["layout"] == "serial" else "StrongPair")

    def names(items):
        return "#[" + ", ".join("`" + n for n in items) + "]"

    lines = ["import Strong.Link", *(f"import {m}" for m in sorted(imports)),
             "", "run_cmd do",
             '  let some dir ← IO.getEnv "STRONG_COMPONENT" | throwError "Missing STRONG_COMPONENT"',
             f"  StrongLink.replay dir {names(sorted(private))}",
             f"    `Strong.{name} {names(data['declarations'])}"]
    return "\n".join(lines) + "\n"


def install_imports(out, base, inputs, shared):
    """Copy only the transitive prerequisites, with no per-host search paths."""
    folder, data = next(iter(inputs.values()))
    libs = {"Universal": base / "main/.lake/build/lib/lean",
            "Rule54Lean": base / "upstream/.verify"}
    source = {"Universal": HERE.parent, "Rule54Lean": base / "upstream"}

    def install(module):
        pkg = module.split(".")[0]
        if pkg in {"Init", "Lean", "Std"}:
            return
        dest = out.joinpath(*module.split(".")).with_suffix(".olean")
        if dest.exists():
            return
        if module in shared:
            deps = data["sources"][module]["imports"]
            origin = folder / dest.name
        else:
            rel = Path(*module.split(".")).with_suffix(".lean")
            deps = check.Module(module, source[pkg] / rel, libs[pkg]).imports()
            origin = libs[pkg] / rel.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(origin, dest)
        for dep in deps:
            install(dep)

    for m in sorted(shared):
        install(m)
    for _, item in inputs.values():
        for src in item["sources"].values():
            for dep in src["imports"]:
                if dep not in item["sources"]:
                    install(dep)


def compile_module(out, env, rel, folder=None):
    print(f"Checking {rel}", flush=True)
    extra = {} if folder is None else {"STRONG_COMPONENT": str(folder.resolve())}
    subprocess.run(["lean", "-j1", "-s262144", "-o", rel + ".olean", rel + ".lean"],
                   env={**env, **extra}, cwd=out, check=True)


def assemble(out, inputs, shared, env):
    """Test the finished library with only the output directory on LEAN_PATH."""
    for name, (_, data) in inputs.items():
        path = out / "Strong" / (name + ".lean")
        if path.read_text() != component_source(name, data, shared):
            raise ValueError(f"Stale component {name}")
    for name in ("Strong", "Client"):
        shutil.copyfile(HERE / (name + ".lean"), out / (name + ".lean"))
    compile_module(out, env, "Strong")
    subprocess.run(["lean", "-s262144", "Client.lean"], env=env, cwd=out, check=True)
    manifest = dict(toolchain=env["ELAN_TOOLCHAIN"], upstream=check.pinned.REV,
                    components={k: digest(f / "sources.json") for k, (f, _) in inputs.items()},
                    shared=sorted(shared), sources={str(p.relative_to(out)): digest(p)
                        for p in sorted(out.rglob("*.lean"))})
    (out / "sources.json").write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    print(f"Verified import Strong with LEAN_PATH={out}", flush=True)


def build(out, base, nine, serial, jobs):
    check.check_manifest()
    check.pinned.verified_sources(base / "upstream", out)
    toolchain = (base / "upstream/lean-toolchain").read_text().strip()
    inputs = dict(components(nine, serial, toolchain))
    shared = common_modules(inputs)
    print(f"{len(shared)} shared modules", flush=True)
    install_imports(out, base, inputs, shared)
    env = dict(os.environ, ELAN_TOOLCHAIN=toolchain, LEAN_PATH=str(out))
    (out / "Strong").mkdir()
    shutil.copyfile(HERE / "Link.lean", out / "Strong/Link.lean")
    compile_module(out, env, "Strong/Link")
    for module in ("Instance", "InstanceBinary"):
        shutil.copyfile(HERE.parent / "Rule54" / (module + ".lean"), out / (module + ".lean"))
        compile_module(out, env, module)

    def link(name):
        folder, info = inputs[name]
        rel = f"Strong/{name}"
        (out / (rel + ".lean")).write_text(component_source(name, info, shared))
        compile_module(out, env, rel, folder)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(link, inputs))
    assemble(out, inputs, shared, env)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--keep", type=Path, required=True, help="unused output directory")
    p.add_argument("--reuse", type=Path, help="trusted retained upstream and Universal prerequisites")
    p.add_argument("--nine", type=Path, help="trusted retained nine-line build")
    p.add_argument("--serial", type=Path, help="trusted retained serial build")
    p.add_argument("--jobs", type=int, default=2, help="parallel Lean checks")
    a = p.parse_args()
    if a.jobs < 1 or a.keep.exists():
        p.error("use a positive job count and an unused output directory")
    if bool(a.nine) != bool(a.serial):
        p.error("--nine and --serial are used together")
    with tempfile.TemporaryDirectory() as temp:
        if not a.nine:
            a.nine, a.serial = Path(temp) / "nine", Path(temp) / "serial"
            for folder, flags in [(a.nine, []), (a.serial, ["--serial"])]:
                base = ["--reuse", a.reuse] if a.reuse else []
                subprocess.run([sys.executable, "-B", HERE / "check.py", "--keep", folder,
                                "--jobs", str(a.jobs), *flags, *base], check=True)
                a.reuse = a.reuse or a.nine
        base = (a.reuse or a.nine).resolve()
        if not (base / "upstream").is_dir():
            p.error("provide --reuse with the retained upstream prerequisites")
        a.keep.mkdir(parents=True)
        build(a.keep.resolve(), base, a.nine.resolve(), a.serial.resolve(), a.jobs)


if __name__ == "__main__":
    main()
