"""Reuse the physical port proofs with one line and the general gap invariant.

The serial word includes a clock at zero and data at later slots. Thus the
clock-only input simplification in PortPins is inappropriate for this bank.
The free flight between slots and the clipped crossing proofs are unchanged.
"""
from pathlib import Path

HERE = Path(__file__).resolve().parent
COMMON = HERE.parent / "Common"


def source(name):
    return (COMMON / f"{name}.lean").read_text()


def banks():
    # Extend the existing corridor proof with the weaker gap hypothesis.
    gap = source("PortBounds").split("theorem bounds ", 1)[1]
    gap = gap.replace("Allowed W A", "AllowedGap W A").replace("approach ", "approachGap ")
    gap = gap.replace("slot r hr", "slotGap r hr").replace("#print axioms bounds",
                                                            "#print axioms boundsGap")
    bank = source("PortBanks")
    return """import PortLayout

/-! Corridor bounds with the serial write schedule. -/
namespace CA.Echo.Port.Lead
open Gate.Assembly Diagonal.Pair.Echo
set_option maxHeartbeats 2000000

theorem boundsGap """ + gap + """
namespace CA.Echo.Port.Cross.Layout
open Gate.Assembly
set_option maxHeartbeats 2000000

""" + bank[bank.index("def height"):bank.index("def group")] + """
def Narrow (p : C) := ∀ x y, p x y = true → -268 ≤ x-y ∧ x-y ≤ 268

""" + bank[bank.index("theorem narrow_cross"):bank.index("def operating")] + """end CA.Echo.Port.Cross.Layout
"""


def fabric():
    src = source("PortFabric").replace("Allowed (", "AllowedGap (")
    src = src.replace("Lead.film_end ", "Lead.slotGap ")
    src = src.replace("    rw [result]", "    rw [Lead.film,result]")
    src = src.replace("Lead.approach ", "Lead.approachGap ")
    src = src.replace("  exact a.trans (Lead.initial 176 (d.W i) (d.A i) (d.ok i) 10000 16)",
                      """  rw [Lead.film,a,Lead.start,Lead.inbound,Lead.waiting_zero,(d.ok i).1,
    Lead.beam_off,Lead.blank_join,Lead.join_blank]
  rfl""")
    src = src.replace("    exact narrow_active r hr d.W d.A d.ok q 128 (by decide) (by decide) i u h",
                      """    intro x y lit
    have b := Lead.boundsGap r hr 176 (by decide) (by decide) _ _ (d.ok i)
      q 10000 (by decide) (by decide) (by decide) 128 128 (by decide) (by decide)
      u (by omega) x y lit
    unfold Lead.zone at b
    omega""")
    src = src[:src.index("    have b := Lead.finite")] + """    exact (show Bounded (join (Lead.north (-16) (d.W i 0)) (Lead.south (-16) (d.W i 0))) from by
      refine ⟨100,?_⟩
      intro x y far
      apply Bool.eq_false_iff.mpr
      intro on
      have := Lead.pair_support (-16) (d.W i 0) x y on
      unfold Gate.dist at far
      omega)
""" + src[src.index("  step := by"):]
    src = src[:src.index("theorem apart")] + src[src.index("def banks"):]
    src = src.replace("List.finRange 9", "List.finRange 1")
    return src[:src.index("  rw [banks,List.pairwise_map]")] + """  exact List.pairwise_singleton _ _

""" + src[src.index("#print axioms part"):]


def pins():
    src = source("PortPins")
    return src[:src.index("/-- Clock write")] + """/-- The clock pair is already in flight at startup. All three leads
    are connected to the controller from slot one onwards. -/
def access (d : Traffic) (i : Index) := arrivals d i

theorem seed (d : Traffic) (clock : d.W 0 0 = true) (r : Nat) (hr : r ∈ [453,461]) :
    Fabric.layer (banks d r hr) 0 = place 0 (Lead.pair (-16) true) := by
  change join (Fabric.front (part d 0 r hr) 0) dark = _
  rw [Lead.join_blank,finite_seed,clock]

""" + src[src.index("theorem support_bank"):].replace("#print axioms clock_input\n", "")


def move(loader="SerialLoader"):
    src = source("PortMove").replace("import Loader", f"import {loader}")
    src = src.replace("(clock : d.W 0 = clockWrite)\n    (blank : ∀ i : Index, i≠0 → d.W i 0 = false)",
                      "(clock : d.W 0 0 = true)").replace("seed d clock blank", "seed d clock")
    src = src.replace(" (clock : d.W 0 = clockWrite)", "")
    src = src.replace("rw [Fabric.Relocate.pins,←clock_input d clock i r hr]",
                      "rw [access,Fabric.Relocate.pins,←in_pins d i r hr]")
    for field in ("Index", "row", "extent", "anchor"):
        src = src.replace("Loader." + field, f"{loader}." + field)
    return src


MODULES = ("PortLayout", "SerialLoader", "SerialPorts", "SerialPackets", "SerialPacketCount")


def generate(rule, out, loader="SerialLoader", modules=MODULES):
    """Write the shared port modules beside the host-specific gate tables."""
    for name in modules:
        path = HERE / f"{name}.lean"
        (out / path.name).write_text(path.read_text())
    (out / "PortBanks.lean").write_text(banks())
    (out / "PortFabric.lean").write_text(fabric())
    (out / "PortPins.lean").write_text(pins())
    (out / "PortFence.lean").write_text(source("PortFence").replace("Lead.bounds ", "Lead.boundsGap "))
    (out / "PortMove.lean").write_text(move(loader))
