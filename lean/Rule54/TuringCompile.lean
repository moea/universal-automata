import TuringArith
import TuringExpr
import TuringInput
import TuringLiterals
import TuringRound

/-! Compile structured register commands into a deterministic transducer.
The alphabet depends only on the largest static address, the program and
the scaling constant determine finite control, and both heads start at
the origin. The input length and the saturation limit are computed on tape. -/
namespace Detector.TM
open Tracks

def Val.bound : Val → Nat
  | .lit _ | .size => 0
  | .copy x | .read x | .table _ x | .round x => x
  | .add x y | .sub x y | .band x y => max x y

def Cmd.bound : Cmd → Nat
  | .skip => 0
  | .set d e => max d e.bound
  | .seq p q => max p.bound q.bound
  | .branch x y p q => max (max x y) (max p.bound q.bound)
  | .loop x y p => max (max x y) p.bound
  | .emit x => x

def Val.lower (n d : Nat) : Val → Code n
  | .lit k => literal n d k
  | .size => assign n (d+6) (.copy 3)
  | .copy x => assign n (d+6) (.copy (x+6))
  | .read x => lookup n d x
  | .table t x => lookupTable n d x t
  | .round x => rounding n d x
  | .add x y => TM.add n d x y
  | .sub x y => TM.sub n d x y
  | .band x y => assign n (d+6) (.band (x+6) (y+6))

def Cmd.lower (n : Nat) : Cmd → Code n
  | .skip => Prog.skip
  | .set d e => e.lower n d
  | .seq p q => Prog.seq (p.lower n) (q.lower n)
  | .branch x y p q => less (x+6) (y+6) (p.lower n) (q.lower n)
  | .loop x y p => repeatLess (x+6) (y+6) (p.lower n)
  | .emit x => TM.emit n x

def assemble (p : Cmd) (c : Nat) : Code (p.bound + 7) :=
  Prog.seq (init _ c) (p.lower _)

variable {w a : List Bool} {B n K d : Nat} {v u : Regs}

private theorem Val.bounded (e : Val) (pos : 1 ≤ B) (hb : ∀ i, v i ≤ B) :
    e.eval w B v ≤ B := by
  cases e with
  | lit | size | round | add => exact Nat.min_le_left _ _
  | copy x => exact hb x
  | read | table => exact Nat.le_trans (Loader.bit_bounded _) pos
  | sub x y => exact Nat.le_trans (Nat.sub_le _ _) (hb x)
  | band x y => exact Nat.le_trans Nat.and_le_left (hb x)

theorem Val.sim (e : Val) (hd : d+6 < n) (he : e.bound+6 < n)
    (size : w.length ≤ B) (hb : ∀ i, v i ≤ B) (cap : 2*B+1 < 2^K) :
    Sim w K (e.lower n d) (store v w.length B 0) 0 []
      (store (put v d (e.eval w B v)) w.length B 0) 0 := by
  cases e <;> simp only [lower,eval,bound] at *
  case lit k => exact literal_sim k hd cap
  case size =>
    rw [Nat.min_eq_right size]
    exact writeReg hd (by simp [Op.bound]; omega) trivial rfl (by omega)
  case copy x => exact writeReg hd he trivial rfl (by have := hb x; omega)
  case read x => exact lookup_sim hd he hb cap
  case table t x => exact lookupTable_sim t hd he hb cap
  case round x => exact rounding_sim hd he hb cap
  case add => exact add_sim hd (by omega) (by omega) hb cap
  case sub => exact sub_sim hd (by omega) (by omega) hb cap
  case band x y =>
    have h : v x &&& v y ≤ B := Nat.le_trans Nat.and_le_left (hb x)
    exact writeReg hd (by simp [Op.bound]; omega) trivial rfl (by omega)

/-- Each command preserves the register invariant and returns the input
head to the left endmarker. The output is precisely the list of bits
emitted by the physical transitions, in order. -/
theorem Exec.sim {p : Cmd} (run : Exec w B p v a u) (hn : p.bound+6 < n)
    (pos : 1 ≤ B) (size : w.length ≤ B) (hb : ∀ i, v i ≤ B) (cap : 2*B+1 < 2^K) :
    (∀ i, u i ≤ B) ∧ Sim w K (p.lower n) (store v w.length B 0) 0 a
      (store u w.length B 0) 0 := by
  induction run with
  | skip => exact ⟨hb,Sim.skip⟩
  | @set d e v =>
    rw [Cmd.bound] at hn
    refine ⟨?_,e.sim (by omega) (by omega) size hb cap⟩
    intro i
    unfold put
    split
    · exact e.bounded pos hb
    · exact hb i
  | seq _ _ ih ig =>
    rw [Cmd.bound] at hn
    obtain ⟨hu,h⟩ := ih (by omega) hb
    obtain ⟨ht,g⟩ := ig (by omega) hu
    exact ⟨ht,h.seq g⟩
  | yes lt _ ih =>
    rw [Cmd.bound] at hn
    obtain ⟨hu,h⟩ := ih (by omega) hb
    exact ⟨hu,Sim.yes (by omega) (by omega) (by omega) rfl lt h⟩
  | no ge _ ih =>
    rw [Cmd.bound] at hn
    obtain ⟨hu,h⟩ := ih (by omega) hb
    exact ⟨hu,Sim.no (by omega) (by omega) rfl ge h⟩
  | done ge =>
    rw [Cmd.bound] at hn
    exact ⟨hb,Sim.done (by omega) (by omega) rfl ge⟩
  | more lt _ _ ih ig =>
    have width := hn
    rw [Cmd.bound] at width
    obtain ⟨hu,h⟩ := ih (by omega) hb
    obtain ⟨ht,g⟩ := ig hn hu
    exact ⟨ht,Sim.more (by omega) (by omega) (by omega) rfl lt h g⟩
  | emit => exact ⟨hb,emit_sim hn (by omega)⟩

end Detector.TM
