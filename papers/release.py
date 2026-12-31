"""Bundle the papers, supplements and notes with proof inputs and build manifests."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

import declarations
from proofs import LEAN, ROOT, generate, strong_sources

PROJECT = ROOT.parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def snapshot(metadata):
    return digest(json.dumps(metadata, sort_keys=True, separators=(",", ":")).encode())


def checked(path, expected):
    data = path.read_bytes()
    if digest(data) != expected:
        raise ValueError(f"Stale source {path}")
    return data


def records(joint, nine, serial, library):
    """Validate the compiler pin and recover hashes of generated Lean inputs."""
    cache = joint / "proofs"
    family = LEAN / "Rule54"
    sys.path[:0] = [str(LEAN), str(family)]
    from Rule54 import check
    check.verified_sources(joint / "upstream", joint)
    pin = dict(upstream=check.REV, upstream_sha256=check.DIGEST)
    toolchain = (joint / "upstream/lean-toolchain").read_text().strip()
    stored = {}
    kernel = cache / "replay"
    replay = check.replay
    for module in replay.MODULES:
        checked(kernel / f"{module}.lean", digest((family / "kernel" / f"{module}.lean").read_bytes()))
    batches = {f"{kind}{i}" for kind in ("J", "C") for i in range(0, replay.COUNT, replay.STRIDE)}
    modules = batches | {"Rule54Kernel", "Rule54Native", "Rule54WeakUniversality"}
    generated = {"replay": {m: digest((kernel / f"{m}.lean").read_bytes()) for m in modules}}

    def read(folder, tag):
        data = (folder / "sources.json").read_bytes()
        info = json.loads(data)
        if info["program"] != tag or any(info[k] != v for k, v in pin.items()):
            raise ValueError(f"Wrong build or compiler in {folder}")
        stored[f"verification/{tag}/sources.json"] = data
        generated[tag] = {}
        return info

    for name in ("original", "early", "loader", "combined", "planar"):
        folder = cache if name == "original" else joint / name
        info = read(folder, name)
        if name != "original":
            stored[f"verification/{name}/changes.patch"] = (folder / "changes.patch").read_bytes()
        for module, expected in info["module_sha256"].items():
            rel = Path(*module.split(".")).with_suffix(".lean")
            if (folder / rel).is_file():
                checked(folder / rel, expected)
                generated[name][module] = expected
            elif module == "FiniteRepeat":
                checked(LEAN / "Strong/Common/FiniteRepeat.lean", expected)
            else:
                path = family / rel
                checked(path if path.exists() else family / "variants" / rel, expected)
    components = {}
    for layout, base in (("nine", nine), ("serial", serial)):
        for host in ("Rule453", "Rule461"):
            tag = f"Strong/{layout}/{host}"
            info = read(base / host, tag)
            components[layout.capitalize() + host[4:]] = digest(stored[f"verification/{tag}/sources.json"])
            if info["toolchain"] != toolchain:
                raise ValueError(f"Wrong toolchain for {tag}")
            for module, src in info["sources"].items():
                if src["path"].startswith("generated/"):
                    generated[tag][module] = src["sha256"]
    data = (library / "sources.json").read_bytes()
    info = json.loads(data)
    if (info["components"] != components or info["upstream"] != check.REV or
            info["toolchain"] != toolchain):
        raise ValueError("Library does not match the four finite-start builds")
    stored["verification/Strong/sources.json"] = data
    generated["Strong"] = {}
    for rel, expected in info["sources"].items():
        content = checked(library / rel, expected)
        if rel.startswith("Strong/") and rel != "Strong/Link.lean":
            generated["Strong"][Path(rel).stem] = expected
            stored["verification/" + rel] = content
        else:
            folder = family if rel in {"Instance.lean", "InstanceBinary.lean"} else LEAN / "Strong"
            checked(folder / Path(rel).name, expected)
    if set(generated["Strong"]) != set(components):
        raise ValueError("Missing or unexpected library components")
    return pin, generated, stored


def sources():
    # Allow new manuscript and proof sources in drafts, excluding scratch files.
    names = subprocess.check_output(
        ["git", "ls-files", "-cz", "--",
         "lean", "data", "papers", "LICENSE", "README.md"], cwd=PROJECT)
    # In a working draft a moved manuscript can still have its old path in the index.
    removed = set(subprocess.check_output(
        ["git", "ls-files", "-dz", "--", "papers/*.tex"], cwd=PROJECT).decode().split("\0"))
    added = subprocess.check_output(
        ["git", "ls-files", "-z", "--others", "--exclude-standard", "--",
         "lean/*.lean", "lean/Strong/library.py", "lean/Computability/README.md",
         "lean/Computability/check.py", "lean/Rule54/printed.py", "lean/Rule54/Circuits/replay_452.py",
         "data/replay_balanced.py", "papers/*.tex", "papers/finite-start/supplement.pdf",
         "papers/intrinsic/optimisations.pdf", "papers/rule54/rule54.pdf",
         "papers/rule54/supplement.pdf", "papers/census/supplement.pdf",
         "papers/census/rule110.pdf", "papers/census/clock.pdf",
         "papers/declarations.py", "papers/declarations.json",
         "papers/release.py", "papers/wolfram.py"], cwd=PROJECT)
    for name in (names + added).decode().split("\0"):
        if not name or name in removed or name == "papers/manifest.json" or name.startswith("papers/dist/"):
            continue
        path = PROJECT / name
        if path.is_symlink():
            raise ValueError(f"Unexpected symlink {path}")
        yield name, path.read_bytes()


def bundle(joint, nine, serial, main, library, effective, mathlib):
    # Require the published page and source indexes to match these builds.
    for name, rows in (("proofs.md", generate()), ("finite-start/builds.md", strong_sources(nine, serial))):
        if (ROOT / name).read_text() != "\n".join(rows):
            raise ValueError(f"Regenerate {name} with proofs.py before packaging")
    pin, generated, files = records(joint, nine, serial, library)
    types = declarations.export(joint, nine, serial, main, library, effective, mathlib)
    files["verification/Computability/sources.json"] = (effective / "sources.json").read_bytes()
    files["verification/Printed/sources.json"] = (joint / "printed/sources.json").read_bytes()
    declarations.write(types)
    files.update(sources())
    preamble = (ROOT / "shared/article-preamble.tex").read_text()
    base = re.search(r"\\newcommand\{\\reporev\}\{([a-f0-9]{40})\}", preamble)[1]
    hashes = {name: digest(data) for name, data in files.items()}
    manifest = dict(base_revision=base, **pin,
                    toolchains={name: info["toolchain"] for name, info in types.items()},
                    generated_module_sha256=generated, files_sha256=hashes)
    revision = manifest["snapshot"] = snapshot(manifest)
    files["papers/manifest.json"] = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    (ROOT / "manifest.json").write_bytes(files["papers/manifest.json"])
    dest = ROOT / "dist" / f"automata-{revision[:12]}.zip"
    dest.parent.mkdir(exist_ok=True)
    with ZipFile(dest, "w") as archive:
        for name, data in sorted(files.items()):
            archive.writestr(ZipInfo(name), data, compress_type=ZIP_DEFLATED)
    verify(dest)
    print(dest)


def verify(path):
    with ZipFile(path) as archive:
        manifest = json.loads(archive.read("papers/manifest.json"))
        hashes = manifest["files_sha256"]
        revision = manifest.pop("snapshot")
        if snapshot(manifest) != revision:
            raise ValueError("Snapshot identifier mismatch")
        if sorted(archive.namelist()) != sorted([*hashes, "papers/manifest.json"]):
            raise ValueError("Archive file list mismatch")
        for name, expected in hashes.items():
            if digest(archive.read(name)) != expected:
                raise ValueError(f"Hash mismatch for {name}")
        print(f"Verified {len(hashes)} files in {revision}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    declarations.build_args(commands.add_parser("bundle"))
    commands.add_parser("verify").add_argument("archive", type=Path)
    args = parser.parse_args()
    if args.command == "bundle":
        bundle(args.joint, args.nine, args.serial, args.main, args.library, args.effective, args.mathlib)
    else:
        verify(args.archive)
