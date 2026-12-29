import PlaneSpace
import SerialCount

/-! Each of the two input lanes occupies two diagonals in the initial
    picture. No other sites vary with the tape. -/
namespace CA.SerialLine.Planar
open Gate Gate.Node Gate.Node.System Rule54Lean Tag SourceMachine RadiusLower
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

variable {N : Nat} (M : Machine (Fin N)) (q : Fin N)

theorem space : Linear (fun t => sites M (q,t)) 4 := by
  constructor
  · let lanes := SerialLoader.anchor (translate 1)
    let lines := (List.finRange 2).flatMap fun i => tracks (lanes i)
    refine ⟨lines,by exact Nat.le_refl 4,?_⟩
    apply off_lines fixedSites (fun t => SerialLoader.packets (translate 1) (word M (q,t)))
      (fun _ => rfl)
    intro t p hp
    obtain ⟨s,_,h⟩ := List.mem_flatMap.mp hp
    exact List.mem_flatMap.mpr ⟨s.1, (by decide : ∀ i : Fin 2, i ∈ List.finRange 2) s.1, packet_tracks _ _ _ h⟩
  · refine ⟨2^160 + 32*max 114 (36*bound M 0+49)*2^176, 32*36*48*2^176, ?_⟩
    intro t x y far
    rw [draw_sites]
    apply exterior
    refine Nat.lt_of_le_of_lt (radius_bound M (q,t)) ?_
    have h := width_linear M q t
    omega

theorem any_space : Linear (fun t => anySites M (q,t)) 4 := by
  apply patched (space M q)
  intro t
  rw [anySites,draw_pose,AnyTick.changed_eq]
  rfl

/-- The enable packet alone forces linear radius on every input. -/
theorem required (t : Tape) (r : Nat)
    (fits : Fits (sites M (q,t)) r ∨ Fits (anySites M (q,t)) r) :
    28*RadiusLower.size t*2^176 ≤ r := by
  let w := word M (q,t)
  let a := SerialLoader.anchor (translate 1) 0
  have pkt (p : Point)
      (h : p ∈ pose (alongLine a .Y (-16-((enable w.m : Nat):Int)*Fabric.Q)) .Y H) :
      p ∈ sites M (q,t) := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨(0,enable w.m),List.mem_cons_self,h⟩
  have eq : draw (anySites M (q,t)) =
      shift (-AnyTick.aim.1) (-AnyTick.aim.2) (AnyTick.patch 0 (AnyTick.localView (draw (sites M (q,t))))) := by
    rw [anySites,draw_pose,AnyTick.changed_eq]
    rfl
  have hit := witness (a:=a) (k:=enable w.m) (by decide) pkt eq r fits
  have e : 28*RadiusLower.size t ≤ enable w.m := by
    have b := width_lower M q t
    have h := large (Stream15.input M (q,t)).row.length
    change 28*RadiusLower.size t ≤ 2*2^(exponent (Stream15.input M (q,t)).row.length)
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ e) hit

#print axioms required
#print axioms space
#print axioms any_space
end CA.SerialLine.Planar
