import TuringSim
import TuringCmd

/-! Compute the first power of two at least the given register value,
starting at one. A scratch track holds the successive powers. The
exponent counts iterations in the proof and is never stored. -/
namespace Detector.TM
open Tracks Loader

def rounding (n d x : Nat) : Code n :=
  Prog.seq (assign n 5 .one)
    (Prog.seq (repeatLess 5 (x+6) (assign n 5 (.add 5 5)))
      (Prog.seq (less 5 4 (assign n (d+6) (.copy 5)) (assign n (d+6) (.copy 4)))
        (assign n 5 .zero)))

private def degrees (a : Nat) := if a ≤ 1 then 0 else (a-1).log2+1

private theorem ceiling (a k : Nat) : a ≤ 2^k ↔ degrees a ≤ k := by
  unfold degrees
  split
  · have := Nat.two_pow_pos k
    omega
  · have := Nat.log2_lt (n:=a-1) (k:=k) (by omega)
    omega

variable {n K d x B : Nat} {w : List Bool} {v : Regs}

private theorem scratch {s t : Nat} {o : Op} (hd : 5 < n) (ho : o.bound < n)
    (hv : o.valid (store v w.length B s)) (he : o.eval (store v w.length B s) = t)
    (cap : t < 2^K) :
    Sim w K (assign n 5 o) (store v w.length B s) 0 [] (store v w.length B t) 0 := by
  rw [← put_tmp v w.length B s t,← he]
  exact Sim.op hd ho hv (he.symm ▸ cap)

private theorem save {s t j : Nat} (hd : d+6 < n) (hj : j < n)
    (he : store v w.length B s j = t) (cap : t < 2^K) :
    Sim w K (assign n (d+6) (.copy j)) (store v w.length B s) 0 []
      (store (put v d t) w.length B s) 0 := by
  rw [← put_reg,← he]
  exact Sim.op hd hj trivial (by simp only [Op.eval,he]; exact cap)

private theorem powers (hx : x+6 < n) (hb : v x ≤ B) (cap : 2*B+1 < 2^K)
    (r k : Nat) (h : k+r = degrees (v x)) :
    Sim w K (repeatLess 5 (x+6) (assign n 5 (.add 5 5))) (store v w.length B (2^k)) 0 []
      (store v w.length B (roundUp (v x))) 0 := by
  have hn : 5 < n := by omega
  induction r generalizing k with
  | zero =>
    have done := (ceiling (v x) k).mpr (by omega)
    rw [show roundUp (v x) = 2^k from congrArg (fun a : Nat => 2^a) h.symm]
    exact Sim.done hn hx rfl (Nat.not_lt_of_ge done)
  | succ r ih =>
    have more : 2^k < v x := Nat.lt_of_not_ge (fun e => by
      have := (ceiling (v x) k).mp e
      omega)
    apply Sim.more (a:=[]) (b:=[]) hn hx (by omega) rfl more _ (ih (k+1) (by omega))
    apply scratch (o:=.add 5 5) hn (by simp [Op.bound,hn]) trivial
    · change 2^k + 2^k = 2^(k+1)
      rw [Nat.pow_succ,Nat.mul_two]
    · rw [Nat.pow_succ]
      omega

private theorem clamp (hd : d+6 < n) (cap : 2*B+1 < 2^K) (s : Nat) :
    Sim w K (less 5 4 (assign n (d+6) (.copy 5)) (assign n (d+6) (.copy 4)))
      (store v w.length B s) 0 [] (store (put v d (min B s)) w.length B s) 0 := by
  by_cases h : s < B
  · apply Sim.yes (by omega) (by omega) (by omega) rfl h
    rw [Nat.min_eq_right (Nat.le_of_lt h)]
    exact save hd (by omega) rfl (by omega)
  · apply Sim.no (by omega) (by omega) rfl h
    rw [Nat.min_eq_left (Nat.le_of_not_gt h)]
    exact save hd (by omega) rfl (by omega)

/-- Double the temporary value until it reaches the source, saturate
at B, and restore the scratch track. Source and destination may alias. -/
theorem rounding_sim (hd : d+6 < n) (hx : x+6 < n)
    (hb : ∀ i, v i ≤ B) (cap : 2*B+1 < 2^K) :
    Sim w K (rounding n d x) (store v w.length B 0) 0 []
      (store (put v d (min B (roundUp (v x)))) w.length B 0) 0 := by
  unfold rounding
  have hn : 5 < n := by omega
  apply Sim.thenDo (scratch (o:=.one) (t:=1) hn (by simp [Op.bound]; omega) trivial rfl (by omega))
  apply Sim.thenDo (powers hx (hb x) cap (degrees (v x)) 0 (Nat.zero_add _))
  apply Sim.thenDo (clamp hd cap _)
  exact scratch hn (by simp [Op.bound]; omega) trivial rfl (Nat.two_pow_pos _)

end Detector.TM
