"""Instantiate the physical assembly lemmas for one serial memory port.

Use the common gate, slot, layout and finite-check libraries. The two hosts
have different pin geometry but the same assignment of signal numbers.
All generated data and contacts are checked by the Lean kernel.
"""
from pathlib import Path

import layout

ROOT = Path(__file__).resolve().parent.parent


def template(name, host=None):
    return (ROOT / (f"Rule{host}" if host else "Common") / f"{name}.lean").read_text()


def specialize(src, *edits):
    """Require the exact Lean fragments expected in this part of the template."""
    for old, new, expected in edits:
        found = src.count(old)
        if found != expected:
            raise ValueError(f"Expected {expected} occurrences of {old!r}, found {found}")
        src = src.replace(old, new)
    return src


def cut(src, declaration):
    """Split immediately before a unique declaration, keeping it on the right."""
    marker = "\n" + declaration
    if src.count(marker) != 1:
        raise ValueError(f"Expected one {declaration!r} in the Lean template")
    i = src.index(marker) + 1
    return src[:i], src[i:]


def balanced(rows, start=0):
    if len(rows) == 1:
        return str(rows[0])
    n = len(rows) // 2
    return (f"(if j < {start+n} then {balanced(rows[:n], start)} else "
            f"{balanced(rows[n:], start+n)})")


def table(routes):
    g = routes.g
    assert len(g.kind) == 657
    entries = []
    for i, owner in enumerate(g.kind):
        d, rem = divmod(g.when[owner], layout.Q // 65536)
        assert not rem
        f = routes.ids[layout.End(owner, "side")] if i >= 343 else 0
        entries.append((d, f))
    _, static = cut(template("GateTable"), "def legal")
    static = specialize(static, ("i.val < 667)", "i.val < 343)", 1),
                        ("a < 686)", "a < 346)", 1))
    return """import Std
/-! Owner slots and splitter signals for the serial circuit. -/
namespace CA.Gate.Node.Row
set_option maxHeartbeats 0
set_option maxRecDepth 24000
abbrev Index := Fin 657
def entry (i : Index) : Nat × Nat :=
 let j := i.val
 """ + balanced(entries) + "\n\n" + static


CONSTRAINTS = """open CA.SerialLine.Logic

/-- Indices 2 to 28 are registers, 29 to 31 are external inputs and
32 to 345 are veto outputs. A register gets its input one slot late. -/
def driver (i : Nat) := source ⟨(i-2)%27,Nat.mod_lt _ (by decide)⟩
def legs (i : Nat) := veto ⟨(i-32)%314,Nat.mod_lt _ (by decide)⟩

structure Run where
  s : Streams
  zero : ∀ q, s 0 q = false
  one : ∀ q, s 1 q = true
  start : ∀ i, 2 ≤ i → i < 29 → s i 0 = false
  tick : ∀ q i, 2 ≤ i → i < 29 → s i (q+1) = s (driver i) q
  gates : ∀ q i, 32 ≤ i → i < 346 → s i q = (s (legs i).2 q && !s (legs i).1 q)

"""
PANEL = ("List.finRange 1292)", "List.finRange 657)", 1)
HALT = ("Board.out_halt (a.e q)", "a.s 85 q", 2)
CLOCK = " (clock : d.W 0 = Echo.Port.clockWrite)"


def row(host):
    _, body = cut(template("GateRow", host), "def model ")
    # Match complete proof steps. Never trim from a tactic to the next declaration.
    body = specialize(
        body,
        (".line 165,", ".line 85,", 1),
        ("i < 48 then", "i < 29 then", 1),
        ("i < 667 then", "i < 343 then", 1),
        ("Board.driver i", "driver i", 2),
        ("Board.legs (i+19)", "legs (i+3)", 2),
        ("i+19⟩", "i+3⟩", 1),
        ("a.s 165 q)", "a.s 85 q)", 1),
        ("    change Board.signal (a.e q) i = _\n    rw [Board.input _ i lo (by omega)]\n", "", 1),
        (",Board.registers _ i lo hi,Run.s]", "]", 1),
        ("Board.equations _ (i+19)", "a.gates q (i+3)", 1),
        PANEL, ("no_dup 1292)", "no_dup 657)", 1),
        ("n.a = a.s 165 :=", "n.a = a.s 85 :=", 1),
        ("  have halt : ∀ q, Board.out_halt (a.e q) = a.s 165 q := by intro q; rfl\n"
         "  simp only [halt,scene]", "  simp only [scene]", 1),
        ("Board.out_halt (a.e q) = true", "a.s 85 q = true", 1))
    return ("import GateCell\nimport GateTable\nimport LogicTable\n\n"
            "namespace CA.Gate.Node.Row\nopen Assembly Fabric\n"
            "set_option maxHeartbeats 2000000\nset_option maxRecDepth 24000\n\n"
            + CONSTRAINTS + body)


def startup(host):
    pre, rest = cut(template("GateStartup", host), "private def trial")
    _, boundary = cut(rest, "theorem boundary ")
    return specialize(pre + boundary, PANEL,
                      ("theorem boundary ", "theorem boundary (trial : Run) ", 1))


def gates(routes, out):
    host = routes.host
    (out / "GateTable.lean").write_text(table(routes))
    (out / "GateRow.lean").write_text(row(host))
    (out / "GateAggregate.lean").write_text(
        specialize(template("GateAggregate"), ("List.finRange 1292,", "List.finRange 657,", 1), HALT))
    (out / "GateStartup.lean").write_text(startup(host))


def base_contacts():
    pre, rest = cut(template("HContactBase"), "def loaderId")
    _, rest = cut(rest, "def load (")
    load, rest = cut(rest, "def readId")
    _, tags = cut(rest, "def portTag")
    src = pre + "def loaderId (j : Fin 2) := j.val+29\n" + load + """
def readId (_ : Fin 1) := 31
def writeId (_ : Fin 1) := 345
def probeId (_ : Fin 1) := 42
def crossId (i : Nat) : Nat :=
  if i=190 then 31 else if i=973 then 345 else 0

""" + tags
    return specialize(src,
                      ("List.finRange 1292)", "List.finRange 657)", 2),
                      ("Fin 10)", "Fin 2)", 1), ("Fin 9)", "Fin 1)", 4),
                      ("List.finRange 10)", "List.finRange 2)", 1),
                      ("List.finRange 9)", "List.finRange 1)", 2),
                      ("Loader.anchor", "SerialLoader.anchor", 1),
                      ("  if i.val=0 then [] else\n    [portTag", "  [portTag", 1))


def signals():
    pre, _ = cut(template("HSignals"), "theorem Alignment.bank_input")
    pre = specialize(pre,
                     ("Fin 10 → Loader.Train", "Fin 2 → Loader.Train", 2),
                     ("Fin 10)", "Fin 2)", 1), ("Fin 9)", "Fin 1)", 6),
                     ("Loader.anchor", "SerialLoader.anchor", 1),
                     ("write : ∀ i, i≠0 → ", "write : ∀ i, ", 1))
    return pre + """theorem Alignment.bank_input (h : Alignment s d w)
    (i : Fin 1) (t : Nat) :
    (moved (translate 1) d i hostRule (by decide)).receive t = present s t (bankRx i) := by
  rw [moved_in]
  simp only [access,arrivals,bankRx,present,Path.write,probes,List.map_cons,List.map_map,
    Function.comp_def,List.nil_append,List.cons_append,h.into_cross,moved_tag,h.probe,h.write,
    show Echo.Port.Cross.Layout.period=Q by rfl]
  funext x y
  simp only [Assembly.cover,Assembly.join]
  simp [Bool.or_left_comm]

end CA.Fabric.Path
"""


def system():
    return specialize(template("GateSystem"),
                      ("Fin 10 → Loader.Train", "Fin 2 → Loader.Train", 11),
                      ("Loader.lanes", "SerialLoader.lanes", 3), (CLOCK, "", 3),
                      ("h.bank_input clock", "h.bank_input", 1),
                      ("bank_receive _ _ _ h clock", "bank_receive _ _ _ h", 1),
                      ("takes _ _ _ h clock", "takes _ _ _ h", 1))


def gate_refs(r, tx):
    """The address of the external contact adjoining each route span."""
    owners = {k: 2*i for i, k in enumerate(r.g.kind)}
    loaders = {k: 1314+i for i, k in enumerate(r.g.lanes)}
    memory = {"reply": 1316, "probe": 1316, "top": 1317, "bottom": 1318}
    inhibitory = {b.owner for _, b in r.g.links if b.role == "A"}
    for span in r.spans:
        end = span[5 if tx else 6]
        if isinstance(end, tuple):
            yield 1316 + (1 if tx else 3) + r.through.index(end)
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
    lines = [cut(template("HRef"), "def sender0 :=")[0]]
    for tx, name, side, tags, catalog in (
            (True, "sender", "source", "starts", "allSends"),
            (False, "receiver", "target", "stops", "allReceives")):
        keys = list(gate_refs(r, tx))
        assert len(keys) == len(set(keys)) == 976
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
    (out / "HDict.lean").write_text(specialize(
        template("HDict"),
        ("Fin 1292)", "Fin 657)", 1), ("Fin 1292,", "Fin 657,", 1),
        ("Fin 10)", "Fin 2)", 1), ("Fin 10,", "Fin 2,", 1),
        ("Fin 9)", "Fin 1)", 1), ("Fin 9,", "Fin 1,", 1),
        ("n/2 < 1292 then", "n/2 < 657 then", 1),
        ("n-2584 < 10 then", "n-1314 < 2 then", 1),
        ("n-2584,g", "n-1314,g", 1), ("2584+i.val", "1314+i.val", 1),
        ("(n-2594)/40 < 9 then", "(n-1316)/40 < 1 then", 1),
        ("(n-2594)", "(n-1316)", 2), ("2594+40*i.val", "1316+40*i.val", 1)))
    (out / "HRef.lean").write_text(references(r))
    (out / "GateRealize.lean").write_text(specialize(
        template("GateRealize"), ("Fin 10 → Loader.Train", "Fin 2 → Loader.Train", 1),
        (CLOCK, "", 1), ("a d w h clock", "a d w h", 1)))


def fixed_parts(rule, out):
    """Extract the input-independent clock, hardware and delay calculations."""
    pre, rest = cut(template("PhysicalSeed"), "def load (")
    _, rest = cut(rest, "def clock")
    clock, rest = cut(rest, "theorem load_seed")
    _, rest = cut(rest, "theorem translation")
    margin, _ = cut(rest, "def physical (")
    (out / "FixedClock.lean").write_text(
        pre + clock + margin + "end CA.Gate.Node.System\n")
    fast, _ = cut(template("FastSeed"), "def pixel (")
    (out / "FastSeed.lean").write_text(
        specialize(fast, ("import PhysicalSeed", "import FixedClock", 1)) + "end CA.Gate.Node.System\n")
    panel, _ = cut(template("Literal", rule), "def literal (")
    (out / "Literal.lean").write_text(
        specialize(panel, PANEL) + "end CA.Gate.Node.System\n")


def observe(out):
    """Use the same detector alteration and colour conjugacy as the nine-line build."""
    _, dual = cut(template("GateUniversal"), "theorem exchange")
    dual, _ = cut(dual, "#print axioms encode")
    (out / "SerialTerminal.lean").write_text(
        "import TerminalFacts\n\nnamespace CA.SerialLine.Planar\n"
        "open Gate Gate.Node CA.AnyTick\n" + dual + "end CA.SerialLine.Planar\n")
