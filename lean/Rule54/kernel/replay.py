"""Generate and kernel-check proofs of the pinned manifest in independent batches."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
STRIDE = 512
COUNT = 28314
MODULES = ("Jump", "Builder", "Code", "Words", "Boundary", "Specification", "Assemble")

def defer_reports(source):
    """Move expensive #print axioms traversals to the joint audit in Audit.lean."""
    return "".join(line for line in source.splitlines(keepends=True)
                   if not line.startswith("#print axioms "))


def run(upstream, output, jobs, env):
    """Use only the freshly built .verify modules. Never load the native plugin."""
    work = output / "replay"
    work.mkdir()
    env = dict(env, LEAN_PATH=os.pathsep.join(map(str, (work, upstream / ".verify"))))
    for module in MODULES:
        shutil.copyfile(HERE / (module + ".lean"), work / (module + ".lean"))

    def compile_one(name, source=None):
        if source is not None:
            (work / (name + ".lean")).write_text(source)
        result = subprocess.run(
            ["lean", "-j1", "-s", "262144", "-o", name + ".olean", name + ".lean"],
            cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.stdout:
            print(result.stdout, end="", flush=True)
        result.check_returncode()
        if "declaration uses 'sorry'" in result.stdout:
            raise RuntimeError(f"Admitted proof in {name}")

    for name in MODULES:
        compile_one(name)

    opts = "set_option maxHeartbeats 0\nset_option maxRecDepth 300000\n"
    invoke = "run_cmd Lean.Elab.Command.liftCoreM <| Replay."
    starts = range(0, COUNT, STRIDE)

    def batch(lo):
        count = min(COUNT - lo, STRIDE)
        compile_one(f"J{lo}", "import Builder\n" + opts + invoke +
                    f'makeJumps "../../upstream/BulkData" {lo} {count}\n')
        compile_one(f"C{lo}", f"import J{lo}\nimport Assemble\n" + opts + invoke +
                    f"makeCases {lo} {count}\n")
        print(f"Kernel checked collisions [{lo}, {lo+count})", flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(batch, starts))

    imports = "".join(f"import C{i}\n" for i in starts)
    compile_one("Rule54Kernel", imports + opts + invoke + f"makeFull {STRIDE}\n" + """
namespace Rule54Lean.KernelReplay
theorem all_collisions : Manifest.TransportValid ∧ Manifest.WritersValid :=
  BulkCases.cover Replay.allKeys
end Rule54Lean.KernelReplay
""")

    # Retain the upstream public import and theorem name for its unchanged client.
    compile_one("Rule54Native", """import Rule54Kernel
namespace Rule54Lean.NativeReplay
theorem all_collisions : Manifest.TransportValid ∧ Manifest.WritersValid :=
  KernelReplay.all_collisions
end Rule54Lean.NativeReplay
""")
    name = "Rule54WeakUniversality"
    compile_one(name, defer_reports((upstream / (name + ".lean")).read_text()))
    return work
