"""Instantiate the physical assembly lemmas for one serial memory port.

Use the common gate, slot, layout and finite-check libraries. The two hosts
have different pin geometry but the same assignment of signal numbers.
All generated data and contacts are checked by the Lean kernel.
"""
from pathlib import Path

import layout
import road
from serial_netlist import SerialCircuit

ROOT = Path(__file__).resolve().parent.parent


def template(name, host=None):
    return (ROOT / (f"Rule{host}" if host else "Common") / f"{name}.lean").read_text()


def balanced(rows, start=0):
    if len(rows) == 1:
        return str(rows[0])
    n = len(rows) // 2
    return (f"(if j < {start+n} then {balanced(rows[:n], start)} else "
            f"{balanced(rows[n:], start+n)})")


def table(routes):
    g = routes.g
    assert len(g.kind) == 740
    entries = []
    for i, owner in enumerate(g.kind):
        d, rem = divmod(g.when[owner], layout.Q // 65536)
        assert not rem
        f = routes.ids[layout.End(owner, "side")] if i >= 388 else 0
        entries.append((d, f))
    static = template("GateTable").split("def legal", 1)[1]
    return """import Std
/-! Owner slots and splitter signals for the serial circuit. -/
namespace CA.Gate.Node.Row
set_option maxHeartbeats 0
set_option maxRecDepth 24000
abbrev Index := Fin 740
def entry (i : Index) : Nat × Nat :=
 let j := i.val
 """ + balanced(entries) + "\n\ndef legal" + static.replace("667","388").replace("686","391")


CONSTRAINTS = """open CA.SerialLine.Logic

/-- Indices 2 to 35 are registers, 36 to 38 are external inputs and
39 to 390 are veto outputs. A register gets its input one slot late. -/
def driver (i : Nat) := source ⟨(i-2)%34,Nat.mod_lt _ (by decide)⟩
def legs (i : Nat) := veto ⟨(i-39)%352,Nat.mod_lt _ (by decide)⟩

structure Run where
  s : Streams
  zero : ∀ q, s 0 q = false
  one : ∀ q, s 1 q = true
  start : ∀ i, 2 ≤ i → i < 36 → s i 0 = false
  tick : ∀ q i, 2 ≤ i → i < 36 → s i (q+1) = s (driver i) q
  gates : ∀ q i, 39 ≤ i → i < 391 → s i q = (s (legs i).2 q && !s (legs i).1 q)

"""
REGISTER_LAW = """    cases q with
    | zero => simp [Tap.value,Tap.hold,a.start i lo hi]
    | succ q => simp [Tap.value,Tap.hold,a.tick q i lo hi]
  split
  · exact a.gates q (i+3) (by omega) (by omega)
  · rfl

"""


def row(host):
    src = template("GateRow", host)
    src = ("import GateCell\nimport GateTable\nimport LogicTable\n\n"
           "namespace CA.Gate.Node.Row\nopen Assembly Fabric\n"
           "set_option maxHeartbeats 2000000\nset_option maxRecDepth 24000\n\n"
           + CONSTRAINTS + "def model " + src.split("def model ",1)[1])
    src = src[:src.index("    change Board.signal")] + REGISTER_LAW + src[src.index("def part ("):]
    src = src[:src.index("  have halt :")] + "  simp only [scene]\n  exact obs\n\n" + src[src.index("#print axioms valid"):]
    return (src
            .replace("Board.out_halt (a.e q)", "a.s 92 q")
            .replace("Board.driver", "driver").replace("Board.legs","legs")
            .replace("1292","740").replace("165","92").replace("i < 48","i < 36")
            .replace("i < 667","i < 388").replace("i+19","i+3"))


def startup(host):
    src = template("GateStartup",host)
    src = src[:src.index("private def trial")] + src[src.index("theorem boundary"):]
    return src.replace("1292","740").replace("theorem boundary ", "theorem boundary (trial : Run) ")


def gates(routes, out):
    host = routes.host
    (out / "GateTable.lean").write_text(table(routes))
    (out / "GateRow.lean").write_text(row(host))
    (out / "GateAggregate.lean").write_text(
        template("GateAggregate").replace("1292","740").replace("Board.out_halt (a.e q)", "a.s 92 q"))
    (out / "GateStartup.lean").write_text(startup(host))


def adapt(src):
    return (src.replace("1292","740").replace("Fin 10","Fin 2").replace("Fin 9","Fin 1")
            .replace("finRange 10","finRange 2").replace("finRange 9","finRange 1")
            .replace("Loader.anchor", "SerialLoader.anchor").replace("Loader.lanes", "SerialLoader.lanes")
            .replace(" (clock : d.W 0 = Echo.Port.clockWrite)", "")
            .replace(" (clock : d.W 0 = CA.Echo.Port.clockWrite)", ""))


def base_contacts():
    src = adapt(template("HContactBase"))
    src = (src[:src.index("def loaderId")] + "def loaderId (j : Fin 2) := j.val+36\n"
           + src[src.index("def load ("):src.index("def readId")] + """
def readId (_ : Fin 1) := 38
def writeId (_ : Fin 1) := 390
def probeId (_ : Fin 1) := 49
def crossId (i : Nat) : Nat :=
  if i=226 then 38 else if i=1094 then 390 else 0

""" + src[src.index("def portTag"):])
    return src.replace("  if i.val=0 then [] else\n    [portTag", "  [portTag")


def signals():
    src = adapt(template("HSignals")).replace("i≠0 → ", "")
    return src[:src.index("  rw [moved_in")] + """  rw [moved_in]
  simp only [access,arrivals,bankRx,present,Path.write,probes,List.map_cons,List.map_map,
    Function.comp_def,List.nil_append,List.cons_append,h.into_cross,moved_tag,h.probe,h.write,
    show Echo.Port.Cross.Layout.period=Q by rfl]
  funext x y
  simp only [Assembly.cover,Assembly.join]
  simp [Bool.or_left_comm]

end CA.Fabric.Path
"""


def system():
    src = adapt(template("GateSystem"))
    return (src.replace("h.bank_input clock","h.bank_input")
            .replace("bank_receive _ _ _ h clock","bank_receive _ _ _ h")
            .replace("takes _ _ _ h clock","takes _ _ _ h"))


def gate_refs(r, tx):
    """The address of the external contact adjoining each route span."""
    owners = {k: 2*i for i, k in enumerate(r.g.kind)}
    loaders = {k: 1480+i for i, k in enumerate(r.g.lanes)}
    memory = {"reply": 1482, "probe": 1482, "top": 1483, "bottom": 1484}
    inhibitory = {b.owner for _, b in r.g.links if b.role == "A"}
    for span in r.spans:
        end = span[5 if tx else 6]
        if isinstance(end, tuple):
            yield 1482 + (1 if tx else 3) + r.through.index(end)
        elif end.owner in loaders:
            yield loaders[end.owner]
        elif end.owner == "line":
            yield memory[end.role]
        else:
            # The contacts omit constant zero. In particular, a register
            # uses only B and so its B contact has index zero.
            second = (end.role == "straight" or (end.role == "B" and end.owner in inhibitory))
            yield owners[end.owner] + int(second)


def references(r):
    lines = [template("HRef").split("def sender0 :=")[0]]
    for tx, name, side, tags, catalog in (
            (True, "sender", "source", "starts", "allSends"),
            (False, "receiver", "target", "stops", "allReceives")):
        keys = list(gate_refs(r, tx))
        assert len(keys) == len(set(keys)) == 1097
        flag = str(tx).lower()
        for i in range(0, len(keys), 32):
            k = i // 32
            lines += [f"def {name}{k} := {keys[i:i+32]}",
                      f"theorem {name}{k}Ok : Ledger {flag} Table.piece{k} (codeMask {name}{k}) :=",
                      "  checked_refs _ _ _ (by decide +kernel)"]
        lines += [f"def {name}Mask : Nat := {sum(1 << key for key in keys)}",
                  f"theorem {name}Ledger : Ledger {flag} Table.rows {name}Mask := by",
                  f"  have h := emptyLedger {flag}"]
        for j in reversed(range(k+1)):
            lines.append(f"  have h := {name}{j}Ok.join h")
        lines += ["  exact h", f"theorem {name}Full : Complete {flag} {name}Mask := by",
                  "  unfold Complete", "  decide +kernel",
                  f"theorem {side}_mem (x : Contact) : x ∈ {tags} ↔ x ∈ {catalog} :=",
                  f"  {name}Ledger.equiv {name}Full x", f"#print axioms {side}_mem"]
    return "\n".join(lines + ["end CA.Fabric.Path", ""])


def contacts(r, out):
    (out / "HContactBase.lean").write_text(base_contacts())
    (out / "HSignals.lean").write_text(signals())
    (out / "GateSystem.lean").write_text(system())
    (out / "HDict.lean").write_text(
        adapt(template("HDict")).replace("2584","1480").replace("2594","1482")
        .replace("< 10 then","< 2 then").replace("< 9 then","< 1 then"))
    (out / "HRef.lean").write_text(references(r))
    (out / "GateRealize.lean").write_text(adapt(template("GateRealize")).replace("a d w h clock", "a d w h"))


def fixed_parts(rule, out):
    """Extract the input-independent clock, hardware and delay calculations."""
    startup = template("PhysicalSeed")
    pre = startup[:startup.index("def load (")]
    clock = startup[startup.index("def clock"):startup.index("theorem load_seed")]
    margin = startup[startup.index("theorem translation"):startup.index("def physical (")]
    (out / "FixedClock.lean").write_text(
        pre + clock + margin + "end CA.Gate.Node.System\n")
    fast = template("FastSeed").split("def pixel (",1)[0]
    (out / "FastSeed.lean").write_text(
        fast.replace("import PhysicalSeed","import FixedClock") + "end CA.Gate.Node.System\n")
    panel = template("Literal",rule).split("def literal (",1)[0]
    (out / "Literal.lean").write_text(
        panel.replace("1292","740") + "end CA.Gate.Node.System\n")


def observe(out):
    """Use the same detector alteration and colour conjugacy as the nine-line build."""
    change = template("AnyTick")
    change = change[change.index("def changed "):change.index("variable {N")]
    dual = template("GateUniversal")
    dual = dual[dual.index("theorem exchange"):dual.index("#print axioms encode")]
    (out / "SerialTerminal.lean").write_text(
        "import RunBeacon\n\nnamespace CA.SerialLine.Planar\n"
        "open Gate Gate.Node CA.AnyTick\n" + change + dual + "end CA.SerialLine.Planar\n")
