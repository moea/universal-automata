"""Certify the cells inside the collisions, in independent batches.

kernel/replay.py proves the two ends of each collision from upstream's
witness files. This script reads the same files and proves that the
terminal for one with parameter 18 does not occur in any row in between,
except in the two collisions that start with this terminal. The result is
the module InteriorRuns, whose theorems are the families in InteriorFixtures.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
MODULES = ("InteriorClaims", "InteriorFixtures", "InteriorBuilder")
STRIDE = 625

# Number, family and the intervals [first, last] of its argument. The gap at
# 12 is the terminal for one with parameter 6+12.
FAMILIES = (
    [(3*(k == 18) + j, f"west {k} {j}", [(1, 1250)]) for k in (2, 18) for j in range(3)] +
    [(6 + (k == 18), f"eastward {k}", [(1, 1250)]) for k in (2, 18)] +
    [(8, "passive", [(5, 1240)]), (9, "single", [(0, 3)])] +
    [(10 + i, f"writer 6 false {i}", [(8, 1230)]) for i in range(8)] +
    [(18 + i, f"writer 6 true {i}", [(8, 11), (13, 1221)] if i < 2 else [(8, 1221)])
     for i in range(6)] +
    [(24 + i, f"writer 2 true {i}", [(1231, 1231)]) for i in range(6)])


def batches(first, last):
    return [(lo, min(STRIDE, last + 1 - lo)) for lo in range(first, last + 1, STRIDE)]


def same_sources(work):
    """Refuse a build whose checked modules differ from those in this directory."""
    if not (work / "InteriorRuns.olean").is_file():
        raise SystemExit(f"{work} holds no finished build of interior/replay.py")
    for module in MODULES:
        name = f"{module}.lean"
        if (work / name).read_bytes() != (HERE / name).read_bytes():
            raise SystemExit(f"{name} changed, run interior/replay.py again")


def collisions():
    return sum(b - a + 1 for _, _, parts in FAMILIES for a, b in parts)


def run(upstream, work, jobs, env):
    """Compile into work. LEAN_PATH must contain the kernel replay."""
    for module in MODULES:
        shutil.copyfile(HERE / f"{module}.lean", work / f"{module}.lean")

    def compile_one(name, source=None):
        if source is not None:
            (work / f"{name}.lean").write_text(source)
        result = subprocess.run(
            ["lean", "-j1", "-s", "262144", "-o", f"{name}.olean", f"{name}.lean"],
            cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.stdout:
            print(result.stdout, end="", flush=True)
        result.check_returncode()
        if "declaration uses 'sorry'" in result.stdout:
            raise RuntimeError(f"Admitted proof in {name}")

    for name in MODULES:
        compile_one(name)
    data = os.path.relpath(upstream / "BulkData", work)
    head = "set_option maxHeartbeats 0\nset_option maxRecDepth 300000\n"
    tasks = [(n, lo, size) for n, _, parts in FAMILIES for a, b in parts
             for lo, size in batches(a, b)]

    def batch(task):
        n, lo, size = task
        compile_one(f"I{n}_{lo}", "import InteriorBuilder\n" + head +
                    "run_cmd Lean.Elab.Command.liftCoreM <| "
                    f'Interior.makeRun "{data}" `Interior.run_{n}_{lo} {n} {lo} {size}\n')

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(batch, sorted(tasks, key=lambda t: -t[2])))

    out = ["".join(f"import I{n}_{lo}\n" for n, lo, _ in tasks), "namespace Interior\n"]
    for n, term, parts in FAMILIES:
        for a, b in parts:
            cut = batches(a, b)
            proof = f"run_{n}_{cut[-1][0]}"
            size = cut[-1][1]
            for lo, k in reversed(cut[:-1]):
                proof = f"(Run.append _ {lo} {k} {size} run_{n}_{lo} {proof})"
                size += k
            out.append(f"theorem family_{n}_{a} : Run ({term}) {a} {b+1-a} := {proof}\n")
    out.append("end Interior\n")
    compile_one("InteriorRuns", "".join(out))
    print(f"Excluded the terminal from the interior of {collisions()} collisions", flush=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reuse", type=Path, required=True, help="a check.py --keep build")
    parser.add_argument("--out", type=Path, required=True, help="new directory for the build")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    args.out.mkdir()
    upstream = args.reuse.resolve() / "upstream"
    path = (args.out.resolve(), args.reuse.resolve() / "proofs/replay", upstream / ".verify")
    run(upstream, args.out.resolve(), args.jobs,
        dict(os.environ, ELAN_TOOLCHAIN=(upstream / "lean-toolchain").read_text().strip(),
             LEAN_PATH=os.pathsep.join(map(str, path))))
