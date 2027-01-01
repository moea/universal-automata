"""Check generated route spans in isolation against a trusted Strong build.

DIR/Rule453 and DIR/Rule461 contain HTable.lean and Atlas.lean from serial_routes.py.
With --zone they must come from serial_routes.py --zone. The link and span counts
of the tables are compared with the chosen controller before Lean starts.
Use only trusted generated Lean sources. The check covers paths between the
recorded endpoints, pairwise separation of route trips and the local coordinates
and times at the memory. Use check.py --serial to include the circuit and global assembly proofs.
"""

import argparse
import os
from pathlib import Path
import re
import shutil
import tempfile

import check
from Serial.design import DOUBLING, ZONE

COMMON = Path(__file__).resolve().parent / "Common"


def prerequisites(retained, destination):
    """Expose the geometry and memory libraries without the nine-line tables."""
    sources = {p.stem: p for folder in (COMMON, COMMON.parent / retained.name)
               for p in folder.glob("*.lean")}

    def visit(name):
        if name.split(".")[0] in ("Lean", "Std", "Init", "Universal", "Rule54Lean"):
            return
        if name in ("HTable", "Atlas", "HScan") or name not in sources:
            raise SystemExit(f"Unexpected table dependency {name}")
        obj = check.Module(name, sources[name], retained)
        dest = destination / obj.target.name
        if dest.exists():
            return
        if not obj.target.is_file():
            raise SystemExit(f"Missing retained object {obj.target}")
        dest.symlink_to(obj.target)
        for dep in obj.imports():
            visit(dep)

    visit("HEnvelope")
    visit("Zones")
    visit("PortWindows")


def same_bus(count):
    """Keep the cursor across piece boundaries, including a split bus."""
    source = (COMMON / "HBatch.lean").read_text()
    # Reuse the generic cursor implementation, before the published instance.
    header, marker, _ = source.partition("def batch0 : Cursor")
    if not marker:
        raise SystemExit("Cannot locate the generic scan in HBatch.lean")
    lines = [header, "def batch0 : Cursor := ⟨0,[]⟩"]
    for i in range(count):
        lines.append(f"theorem sub{i} : batch{i}.check piece{i} = true := by decide +kernel")
        lines.append(f"def batch{i+1} := batch{i}.advance piece{i}")
    lines += ["theorem measured : scan 0 [] Table.rows = true := by",
              "  change batch0.check Table.pieces.flatten = true", "  unfold Table.pieces"]
    for i in range(count):
        lines += ["  rw [List.flatten_cons]", f"  refine Cursor.append batch{i} _ _ sub{i} ?_"]
    lines += ["  rfl", "end CA.Fabric.Path"]
    return "\n".join(lines) + "\n"


def zone_batch(indices):
    lines = ["import Zones", "import Atlas", "import HTable",
             "namespace CA.Fabric.Path.Zones", "open Table",
             "set_option maxRecDepth 30000", "set_option maxHeartbeats 0"]
    for i in indices:
        lines.append(f"theorem verified{i} : piece{i}.all (check owner atlas) = true "
                     ":= by decide +kernel")
    return "\n".join([*lines, "end CA.Fabric.Path.Zones", ""])


# This version of HNetwork.network_clear quantifies over arbitrary signals
# and avoids importing the nine-line installation's port definitions.
SEPARATION = """
end Zones

theorem separated (bits : Nat → Nat → Bool) :
    (Table.rows.attach.flatMap fun x =>
      x.val.trips (Table.checked _ x.property) (bits x.val.id)).Pairwise
        (fun a b => Apart a.part b.part) := by
  obtain ⟨v,p⟩ := scanned _ _ _ measured
  rw [List.pairwise_flatMap]
  constructor
  · intro x _
    exact internal_clear _ _ (v _ x.property).1
      (compile_legs x.val.start (bits x.val.id) _ _ (x.val.ready (Table.checked _ x.property)).1)
      (Table.routes_checked _ x.property _).2
  · have both : Table.rows.attach.Pairwise (fun a b => SameClear a.val b.val) := by
      apply List.pairwise_map.mp
      change Table.rows.attach.unattach.Pairwise SameClear
      rwa [List.unattach_attach]
    apply both.imp
    intro x y same
    by_cases h : x.val.bus=y.val.bus
    · exact elsewhere x.val y.val _ _ _ _ (same h)
    · exact Zones.checked (Zones.safe _ x.property) (Zones.safe _ y.property) h _ _ _ _

open Lean
run_cmd do
  let roots := #[``Table.routes_checked, ``separated, ``SerialCuts.safe,
    ``SerialCuts.leads, ``SerialCuts.crossings]
  let env ← getEnv
  let (_, s) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected route axiom {ax}"
end CA.Fabric.Path
"""


def combine(count, batches, cuts="SerialCuts"):
    lines = [*(f"import {name}" for name in batches), "import SameBus", f"import {cuts}",
             "import Lean.Elab.Command", "import Lean.Util.CollectAxioms",
             "namespace CA.Fabric.Path", "namespace Zones", "open Table",
             "set_option maxRecDepth 30000", "set_option maxHeartbeats 0",
             "theorem safe (s : Span) (h : s ∈ Table.rows) : check owner atlas s=true := by",
             "  obtain ⟨w,hw,h⟩ := List.mem_flatten.mp h",
             "  suffices w.all (check owner atlas) = true from List.all_eq_true.mp this s h",
             "  simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at hw"]
    for i in range(count - 1):
        lines += ["  rcases hw with rfl|hw", f"  · exact verified{i}"]
    lines.append(f"  rw [hw]; exact verified{count-1}")
    return "\n".join(lines) + SEPARATION.replace("SerialCuts.", f"{cuts}.")


def check_layout(table, design):
    """Refuse tables that were routed for another controller."""
    rows = re.findall(r"^  ⟨(\d+),", table.read_text(), re.M)
    found = len(set(rows)), len(rows)
    if found == (design.links, design.spans):
        return
    links, spans = found
    told = f"{table} has {links} links and {spans} spans"
    for other, advice in ((DOUBLING, "without --zone"), (ZONE, "with --zone")):
        if found == (other.links, other.spans):
            raise SystemExit(f"{told}, the {other.title} layout. Run this check {advice}.")
    raise SystemExit(f"{told}, but the {design.title} layout has {design.links} and {design.spans}.")


def plan(rule, source, work, build, design=DOUBLING):
    host = f"Rule{rule}"
    dest = work / host
    dest.mkdir()
    prerequisites(build / host, dest)
    for name, dep in (("HTable", "HCompiler"), ("Atlas", "ZonesBase")):
        path = source / host / f"{name}.lean"
        if not path.is_file() or list(check.Module(name, path, dest).imports()) != [dep]:
            raise SystemExit(f"Expected a generated {path} importing {dep}")
        if name == "HTable":
            check_layout(path, design)
        shutil.copyfile(path, dest / path.name)
    proof_sources(dest, COMMON.parent / f"{design.cuts}.lean")
    modules = {p.stem: check.Module(p.stem, p, dest) for p in dest.glob("*.lean")}
    return {m: [modules[d] for d in m.imports() if d in modules] for m in modules.values()}


def proof_sources(dest, cuts=COMMON.parent / "SerialCuts.lean"):
    host = dest.name
    table = (dest / "HTable.lean").read_text()
    numbers = re.findall(r"^def piece(\d+) : List Span :=", table, re.M)
    count = len(numbers)
    if not count or list(map(int, numbers)) != list(range(count)):
        raise SystemExit(f"{host} requires consecutive nonempty piece numbering from zero")
    print(f"{host}: checking {count} table pieces", flush=True)
    shutil.copyfile(COMMON / "HScan.lean", dest / "HScan.lean")
    shutil.copyfile(cuts, dest / cuts.name)
    (dest / "SameBus.lean").write_text(same_bus(count))
    batches = []
    for i in range(0, count, 3):
        name = f"RouteZones{i}"
        batches.append(name)
        (dest / f"{name}.lean").write_text(zone_batch(range(i, min(count, i+3))))
    (dest / "RouteAudit.lean").write_text(combine(count, batches, cuts.stem))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dir", type=Path, help="generated route data")
    parser.add_argument("--base", required=True, type=Path, help="retained prerequisite build")
    parser.add_argument("--build", required=True, type=Path, help="retained Strong host objects")
    parser.add_argument("--zone", action="store_true",
                        help="the routes are those of the zone controller, from serial_routes.py --zone")
    parser.add_argument("--rule", type=int, choices=check.EXCHANGE, help="check one host only")
    parser.add_argument("--jobs", type=int, default=4, help="maximum concurrent Lean processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    rules = [args.rule] if args.rule else list(check.EXCHANGE)
    base = args.base.resolve()
    libs = base / "main/.lake/build/lib/lean", base / "upstream/.verify"
    if not all(d.is_dir() for d in libs):
        parser.error("--base needs the retained main and upstream libraries")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        check.pinned.verified_sources(base / "upstream", work)
        env = dict(os.environ, ELAN_TOOLCHAIN=(base / "upstream/lean-toolchain").read_text().strip())
        graph = {}
        for rule in rules:
            graph.update(plan(rule, args.dir.resolve(), work, args.build.resolve(),
                              ZONE if args.zone else DOUBLING))
        check.replay(graph, args.jobs, libs, env)
        for rule in rules:
            print(f"Rule {rule} {'zone' if args.zone else 'serial'} layout: verified spans, pairwise route separation, memory contacts and axioms.")


if __name__ == "__main__":
    main()
