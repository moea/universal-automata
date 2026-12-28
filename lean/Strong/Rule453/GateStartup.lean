import GateGuard
namespace CA.Gate.Node.Row
open Assembly Fabric
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

def initial (i : Index) : Sites :=
  if i.val=0 then pose (position (translate 1) 0 .fork) .eye
      (forkRest453 ++ pose (-16,-16) .eye H)
  else pose (cell i).p .eye (gate (cell i).kind).rest

def static : Scene := cover ((List.finRange 1292).map (fun i => draw (initial i)))

theorem per_gate (a : Run) (i : Index) : front (part a i) 0 = draw (initial i) := by
  unfold initial
  split
  · rename_i zero
    have q : i=0 := Fin.ext zero
    subst i; exact boot a
  · exact rest _ _ (by assumption)

theorem lit (x y : Int) :
    static x y = true ↔ ∃ i, draw (initial i) x y = true := by
  rw [static,components]
  constructor
  · rintro ⟨i,_,h⟩; exact ⟨i,h⟩
  · rintro ⟨i,h⟩; exact ⟨i,contains _ _,h⟩

theorem startup (a : Run) : front (bank a) 0 = static := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [lit]
  exact (standard.pixels a 0 x y).trans (exists_congr (fun i => by rw [per_gate]))

private def trial : Run where
  e := Nat.rec (fun _ => false) (fun _ p => Board.feedback p)
  start := fun _ _ _ => rfl
  tick := fun _ _ _ _ => rfl

theorem boundary (x y : Int) (h : 2^160 < Gate.dist x y) : static x y = false := by
  cases e : static x y with
  | false => rfl
  | true =>
    obtain ⟨i,g⟩ := (lit _ _).mp e
    rw [←per_gate trial i,scene] at g
    have u := ((cell i).station trial.s).bound _ _ _ g
    have v := Guard.center trial i
    simp only [Close,Guard.column,Guard.pitchX,dist] at h u v
    omega

#print axioms startup
#print axioms boundary
end CA.Gate.Node.Row
