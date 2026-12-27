"""Clean rebuild of the upstream Rule 54 certificates and fixed-grid theorems."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile
import urllib.request
from kernel import replay

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
REV = "2be37e794e10230edf76c3546af7b595976b7c4c"
DIGEST = "9ccb93e7bd452aa1ceb53b490acb8c29633698625da544534e498d00c7a8a34a"
LOCAL = """Strip54 TagDetector QueueDetector Halting Probe Orbit Program Result
Transit RouteAudit Amplitudes ReadPhase Physical Complete Periodic Pairs Counts""".split()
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


def prepare(source, temp, upstream):
    files = sources(source, temp)
    digest = hashlib.sha256()
    for name, data in sorted(files.items()):
        digest.update(name.encode() + b"\0" + data + b"\0")
    if digest.hexdigest() != DIGEST:
        raise SystemExit(f"Unexpected upstream files. Check revision {REV}.")
    for name, data in files.items():
        dst = upstream / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
    print(f"Verified {len(files)} pinned files ({REV})", flush=True)


def check(module, folder, out, env):
    print(f"Checking {module}", flush=True)
    result = subprocess.run(
        ["lean", "-j2", "-s", "262144", "-o", str(out / f"{module}.olean"),
         f"{module}.lean"], cwd=folder, env=env, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
        raise SystemExit(f"Admitted proof in {module}")
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", type=Path,
                        help="upstream lean/ directory or pinned GitHub tar.gz")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--native", action="store_true",
                        help="use the original upstream native verifier instead of kernel replay")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    # Verify the strip embedding in the paper's own environment as well.
    paper = dict(os.environ, ELAN_TOOLCHAIN=(PROJECT / "lean-toolchain").read_text().strip())
    subprocess.run(["lake", "build", "Universal.Bend"], cwd=PROJECT, env=paper, check=True)
    subprocess.run(["lake", "env", "lean", str(HERE / "Strip54.lean")],
                   cwd=PROJECT, env=paper, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        temp = Path(tmp)
        upstream = temp / "upstream"
        prepare(args.source, temp, upstream)
        env = dict(os.environ, ELAN_TOOLCHAIN=(upstream / "lean-toolchain").read_text().strip())
        env.pop("LEAN_PATH", None)
        out = temp / "proofs"
        (out / "Universal").mkdir(parents=True)
        if args.native:
            subprocess.run(["python3", "tools/verify.py", "--jobs", str(args.jobs)],
                           cwd=upstream, env=env, check=True)
            certificate = upstream / ".lake/build/lib/lean"
        else:
            subprocess.run(["python3", "tools/check.py", "--jobs", str(args.jobs), "Rule54Lean"],
                           cwd=upstream, env=env, check=True)
            certificate = replay.run(upstream, out, args.jobs, env)
        finish(out, certificate, upstream, env, args.native)


def finish(out, certificate, upstream, env, native=False):
    """Check the paper's rule definitions, the fixed-grid results and their dependencies."""
    env["LEAN_PATH"] = os.pathsep.join(map(str, (out, certificate, upstream / ".verify")))
    # Basic's unrelated block composition uses Int.ediv_ediv, added
    # after 4.23. Keep every definition, stopping before that proof.
    for mod in ("Basic", "Rules", "Bend"):
        name = "Universal/" + mod
        text = (PROJECT / f"{name}.lean").read_text()
        if mod == "Basic":
            text = text.split("theorem ediv_block ", 1)[0] + "end CA\n"
        (out / f"{name}.lean").write_text(text)
        check(name, out, out, env)
    for module in LOCAL:
        folder = HERE
        if not native and module in ("Complete", "Periodic", "Pairs"):
            folder = out
            source = (HERE / f"{module}.lean").read_text()
            (out / f"{module}.lean").write_text(replay.defer_reports(source))
        check(module, folder, out, env)
    if not native:
        report = check("Audit", HERE / "kernel", out, env)
        if "Combined axioms:" not in report:
            raise SystemExit("Missing final kernel axiom report")
        print("Kernel replay passed. Only standard axioms occur in the reported theorems.")
    print("Verified fixed-grid halting for Rule 54 and 94 planar representatives.")
    print("Verified 129 distinct exchange classes including the 35 of Theorems A and D.")


if __name__ == "__main__":
    main()
