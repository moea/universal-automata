"""Instantiate the physical assembly lemmas for one serial memory port.

The design gives the counts, wire numbers and loader of one of the two
controllers of design.py.

Use the common gate, slot, layout and finite-check libraries. The two hosts
have different pin geometry but the same assignment of signal numbers.
All generated data and contacts are checked by the Lean kernel.
"""
from dataclasses import dataclass
from pathlib import Path
import re

import layout
from Serial.design import DOUBLING

ROOT = Path(__file__).resolve().parent.parent
CONTACT_MODULES = {"HContactBase", "HSignals", "GateSystem", "GateRealize", "HDict"}


def template(name, host=None):
    return (ROOT / (f"Rule{host}" if host else "Common") / f"{name}.lean").read_text()


@dataclass(frozen=True)
class ContactLayout:
    """Index domains and disjoint address ranges used by HDict and the two ledgers."""

    stations: int
    lanes: int
    banks: int

    @property
    def first_lane(self):
        return 2 * self.stations

    @property
    def first_bank(self):
        return self.first_lane + self.lanes

    def instantiate(self, name):
        """Specialize domain sizes independently of how often a lemma uses them.

        Only these five modules use the three numeric Fin domains as station,
        loader or memory indices. Other modules have unrelated Fin types.
        Address constants occur only in HDict.find and HDict.Complete.
        """
        if name not in CONTACT_MODULES:
            raise ValueError(f"Unknown contact module {name}")
        sizes = {NINE.stations: self.stations, NINE.lanes: self.lanes, NINE.banks: self.banks}
        bases = {NINE.first_lane: self.first_lane, NINE.first_bank: self.first_bank}

        def parameters(code, pattern, mapping):
            def parameter(m):
                value = int(m[2])
                if value not in mapping:
                    raise ValueError(f"Unexpected contact parameter {m[0]!r} in {name}")
                return m[1] + str(mapping[value])

            return re.sub(pattern, parameter, code)

        src = parameters(template(name), r"\b((?:Fin|List\.finRange)\s+)(\d+)\b", sizes)
        if name != "HDict":
            return src
        # Keep the lookup and coverage proofs verbatim. Only the two
        # definitions that bind the address ranges need parameters.
        prefix, rest = cut(src, "def find ")
        lookup, rest = cut(rest, "theorem from_catalog ")
        shared, rest = cut(rest, "def Complete ")
        coverage, suffix = cut(rest, "theorem Ledger.equiv ")
        lookup = parameters(lookup, r"(<\s*)(\d+)(?=\s+then)", sizes)
        lookup = parameters(lookup, r"(\bn\s*-\s*)(\d+)\b", bases)
        coverage = parameters(coverage, r"(\(\s*)(\d+)(?=\s*\+)", bases)
        return prefix + lookup + shared + coverage + suffix


NINE = ContactLayout(stations=1292, lanes=10, banks=9)


def contact_layout(design):
    return ContactLayout(stations=design.stations, lanes=design.lanes, banks=design.banks)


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


def table(routes, design=DOUBLING):
    g = routes.g
    assert ContactLayout(len(g.kind), len(g.lanes), len(g.banks)) == contact_layout(design)
    entries = []
    for i, owner in enumerate(g.kind):
        d, rem = divmod(g.when[owner], layout.Q // 65536)
        assert not rem
        f = routes.ids[layout.End(owner, "side")] if i >= design.first_fork else 0
        entries.append((d, f))
    return f"""import Std
/-! Owner slots and splitter signals for the {design.title} circuit. -/
namespace CA.Gate.Node.Row
set_option maxHeartbeats 0
set_option maxRecDepth 24000
abbrev stationCount := {design.stations}
abbrev Index := Fin stationCount
def entry (i : Index) : Nat × Nat :=
 let j := i.val
 """ + balanced(entries) + "\n\n" + "end CA.Gate.Node.Row\n"


CLOCK = " (clock : d.W 0 = Echo.Port.clockWrite)"


def gates(routes, out, design=DOUBLING):
    (out / "GateTable.lean").write_text(table(routes, design))


def base_contacts(design=DOUBLING):
    pre, rest = cut(contact_layout(design).instantiate("HContactBase"), "def loaderId")
    _, rest = cut(rest, "def load (")
    load, rest = cut(rest, "def readId")
    _, tags = cut(rest, "def portTag")
    reply, write = design.crossings
    src = pre + f"def loaderId (j : Fin 2) := j.val+{design.first_pin}\n" + load + f"""
def readId (_ : Fin 1) := {design.reply}
def writeId (_ : Fin 1) := {design.write}
def probeId (_ : Fin 1) := {design.probe}
def crossId (i : Nat) : Nat :=
  if i={reply} then {design.reply} else if i={write} then {design.write} else 0

""" + tags
    return specialize(src,
                      ("Loader.anchor", f"{design.loader}.anchor", 1),
                      ("  if i.val=0 then [] else\n    [portTag", "  [portTag", 1))


def signals(design=DOUBLING):
    pre, _ = cut(contact_layout(design).instantiate("HSignals"), "theorem Alignment.bank_input")
    pre = specialize(pre,
                     ("Loader.anchor", f"{design.loader}.anchor", 1),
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


def system(design=DOUBLING):
    return specialize(contact_layout(design).instantiate("GateSystem"),
                      ("Loader.lanes", f"{design.loader}.lanes", 3), (CLOCK, "", 3),
                      ("h.bank_input clock", "h.bank_input", 1),
                      ("bank_receive _ _ _ h clock", "bank_receive _ _ _ h", 1),
                      ("takes _ _ _ h clock", "takes _ _ _ h", 1))


def gate_refs(r, tx, design=DOUBLING):
    """The address of the external contact adjoining each route span."""
    places = contact_layout(design)
    owners = {k: 2*i for i, k in enumerate(r.g.kind)}
    loaders = {k: places.first_lane+i for i, k in enumerate(r.g.lanes)}
    # Sends list the reply before crossings. Receives list the probe and
    # both write particles first. These are the orders in HDict.banks.
    memory = ("reply",) if tx else ("probe", "top", "bottom")
    inhibitory = {b.owner for _, b in r.g.links if b.role == "A"}
    for span in r.spans:
        end = span[5 if tx else 6]
        if isinstance(end, tuple):
            yield places.first_bank + len(memory) + r.through.index(end)
        elif end.owner in loaders:
            yield loaders[end.owner]
        elif end.owner == "line":
            yield places.first_bank + memory.index(end.role)
        else:
            # The contacts omit constant zero. In particular, a register
            # uses only B and so its B contact has index zero.
            second = (end.role == "straight" or (end.role == "B" and end.owner in inhibitory))
            yield owners[end.owner] + int(second)


def references(r, design=DOUBLING):
    lines = [cut(template("HRef"), "def sender0 :=")[0]]
    for tx, name, side, tags, catalog in (
            (True, "sender", "source", "starts", "allSends"),
            (False, "receiver", "target", "stops", "allReceives")):
        keys = list(gate_refs(r, tx, design))
        assert len(keys) == len(set(keys)) == design.spans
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


def contacts(r, out, design=DOUBLING):
    (out / "HContactBase.lean").write_text(base_contacts(design))
    (out / "HSignals.lean").write_text(signals(design))
    (out / "GateSystem.lean").write_text(system(design))
    (out / "HDict.lean").write_text(contact_layout(design).instantiate("HDict"))
    (out / "HRef.lean").write_text(references(r, design))
    (out / "GateRealize.lean").write_text(specialize(
        contact_layout(design).instantiate("GateRealize"),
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
        panel + "end CA.Gate.Node.System\n")


def observe(out, line="SerialLine", name="SerialTerminal"):
    """Use the same detector alteration and colour conjugacy as the nine-line build."""
    _, dual = cut(template("GateUniversal"), "theorem exchange")
    dual, _ = cut(dual, "#print axioms encode")
    (out / f"{name}.lean").write_text(
        f"import TerminalFacts\n\nnamespace CA.{line}.Planar\n"
        "open Gate Gate.Node CA.AnyTick\n" + dual + f"end CA.{line}.Planar\n")
