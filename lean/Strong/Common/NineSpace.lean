import PlaneSpace
import AnyTick

/-! In the compiled nine-line drawing the header is zero, leaving only
    five of the ten loader lanes. Each uses two values of x+y. -/
namespace CA.Strong
open Gate Gate.Node Gate.Node.System Rule54Lean Tag SourceMachine RadiusLower
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

variable {N : Nat} (M : Machine (Fin N)) (q : Fin N)

theorem startup_bound (b : Nat) : 2^Stream15.Hardware.delay b ≤ 4*(6*b+48) := by
  have e : Stream15.Hardware.delay b ≤ (6*b+48).log2+2 := by
    unfold Stream15.Hardware.delay
    rw [show 2*(2*6+3*(b+4))+1-1=6*b+48 by omega]
    omega
  have h := Nat.pow_le_pow_right (show 0<2 by decide) e
  have k := Nat.log2_self_le (n:=6*b+48) (by omega)
  rw [Nat.pow_add] at h
  omega

theorem space : Linear (fun t => sites M (q,t)) 10 := by
  constructor
  · let ids : List Loader.Index := [0,6,7,8,9]
    let lines := ids.flatMap fun j => tracks (Loader.anchor (translate 1) j)
    refine ⟨lines,by exact Nat.le_refl 10,?_⟩
    apply off_lines fixedSites (fun t => Loader.Smaller.compressed (word M (q,t))) (fun _ => rfl)
    intro t p hp
    have lane (j : Loader.Index) (hj : j ∈ ids) (i : Nat)
        (h : p ∈ shotAt (word M (q,t)) j i) : p.1+p.2 ∈ lines :=
      List.mem_flatMap.mpr ⟨j,hj,packet_tracks _ _ _ h⟩
    simp only [Loader.Smaller.compressed,List.mem_append,List.mem_flatMap] at hp
    rcases hp with (((h|⟨i,_,h⟩)|h)|⟨i,_,h⟩)|⟨i,_,h⟩
    · exact lane 0 (by decide) 0 h
    · exact lane 6 (by decide) i h
    · exact lane 7 (by decide) _ h
    · exact lane 8 (by decide) i h
    · exact lane 9 (by decide) i h
  · refine ⟨2^160 + 2*(27*bound M 0+192)*2^176,2*27*48*2^176,?_⟩
    intro t x y far
    rw [draw_sites]
    apply Gate.Node.System.exterior
    let b := (Stream15.input M (q,t)).row.length
    change 2^160 + 2*(2^Stream15.Hardware.delay b+3*b)*2^176 < _
    have := startup_bound b
    have h := width_linear M q t
    omega

theorem any_space : Linear (fun t => AnyTick.sites M (q,t)) 10 := by
  apply patched (space M q)
  intro t
  rw [AnyTick.sites,draw_pose,AnyTick.changed_eq]
  rfl

#print axioms startup_bound
/-- The enable packet alone forces linear radius on every input. -/
theorem required (t : Tape) (r : Nat)
    (fits : Fits (sites M (q,t)) r ∨ Fits (AnyTick.sites M (q,t)) r) :
    28*size t*2^176 ≤ r := by
  let w := word M (q,t)
  let a := Loader.anchor (translate 1) 0
  have pkt (p : Point)
      (h : p ∈ pose (alongLine a .Y (-16-(w.T:Int)*Fabric.Q)) .Y H) :
      p ∈ sites M (q,t) := by
    have z : p ∈ shotAt w 0 0 := by
      rw [shotAt, Nat.mul_zero, Nat.add_zero]
      exact h
    apply List.mem_append_right
    simp only [Loader.Smaller.compressed,List.mem_append]
    exact .inl (.inl (.inl (.inl z)))
  have eq : draw (AnyTick.sites M (q,t)) =
      shift (-AnyTick.aim.1) (-AnyTick.aim.2) (AnyTick.patch 0 (AnyTick.localView (draw (sites M (q,t))))) := by
    rw [AnyTick.sites,draw_pose,AnyTick.changed_eq]
    rfl
  have hit := witness (a:=a) (k:=w.T) (by decide) pkt eq r fits
  have e : 28*size t ≤ w.T := by
    have b := width_lower M q t
    have h := Stream15.Hardware.delay_ok (Stream15.input M (q,t)).row.length
    change 28*size t ≤ 2^(Stream15.Hardware.delay (Stream15.input M (q,t)).row.length)
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ e) hit

#print axioms required
#print axioms space
#print axioms any_space
end CA.Strong
