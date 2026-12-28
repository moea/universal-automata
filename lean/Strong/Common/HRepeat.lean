import HStrip
/-! Two compressed runs of repeated physical delay blocks. The first block
has a shortened lead, with its missing steps supplied by the parity stage. -/
namespace CA.Wire
open Gate
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

/-- The input cut can be advanced up to 64 units along the leading ray. -/
def copies (r : Int) : Nat → Int → Link
  | 0,_ => ray (westPort 0) 0
  | n+1,i => chain (ordinary i r) ((diag 512).place (copies r n 0))

theorem zero_ok (B : Int) (hb : 0 ≤ B) :
    Strip (ray (westPort 0) 0) B 0 0 0 0 := by
  have g := stage_enclosed (.free (westPort 0) 0) trivial
  refine ⟨⟨ray_works _ _,g,rfl,?_,by decide⟩,by decide,?_,?_,?_,?_⟩
  · change ((westPort 0).next 0).showAt 0 = _
    rw [at_next]; rfl
  all_goals
    change Fence (move 0 0 .eye false 0).wire _ _
    apply move_fence
    simp [east,west,north,south,Close,alongLine,Frame.act] <;> intros <;> omega

theorem copies_ok (B r : Int) (lo : 128 ≤ r) (hi : r ≤ B)
    (n : Nat) (i : Int) (il : 0 ≤ i) (iu : i ≤ 64) (start : n=0 → i=0) :
    Strip (copies r n i) B i i (512*(n:Int)) (60*(n:Int)+2*((n:Int)*r)) := by
  induction n generalizing i with
  | zero =>
    rw [start rfl]
    simpa [copies] using zero_ok B (by omega)
  | succ n ih =>
    have a := ordinary_ok B i r lo hi il iu
    have b := (ih 0 (by decide) (by decide) (by simp)).translate 512
    rw [Int.add_zero] at b
    have c := a.append b
    rw [copies,Int.natCast_succ,Int.add_mul _ _ r,Int.one_mul,
      show 512*((n:Int)+1)=512+512*n by omega,
      show 60*((n:Int)+1)+2*(n*r+r)=60+2*r+(60*n+2*(n*r)) by omega]
    exact c

def twoRuns (r : Int) (n m : Nat) :=
  if n=0 then copies r m 64 else
    chain (copies (r+1) n 64) ((diag (512*n)).place (copies r m 0))

theorem twoRuns_ok (B r : Int) (lo : 128 ≤ r) (hi : r+1 ≤ B)
    (n m : Nat) (pos : 0 < n+m) :
    Strip (twoRuns r n m) B 64 64 (512*((n:Int)+m))
      (60*((n:Int)+m)+2*(n*(r+1)+m*r)) := by
  unfold twoRuns
  split
  · subst n
    simpa using copies_ok B r lo (by omega) m 64 (by decide) (by decide) (by omega)
  · have a := copies_ok B (r+1) (by omega) hi n 64 (by decide) (by decide) (by omega)
    have b := (copies_ok B r lo (by omega) m 0 (by decide) (by decide) (by simp)).translate (512*n)
    rw [Int.add_zero] at b
    have c := a.append b
    rw [show 512*((n:Int)+m)=512*n+512*m by omega,
      show 60*((n:Int)+m)+2*(n*(r+1)+m*r)=60*n+2*(n*(r+1))+(60*m+2*(m*r)) by omega]
    exact c

def bank (D r : Int) (n m : Nat) :=
  chain (parityStart D) ((diag 512).place (twoRuns r n m))

theorem bank_ok (B D r : Int) (n m : Nat)
    (hi : 256 ≤ B) (lo : 128 ≤ r) (cap : r+1 ≤ B) (pos : 0 < n+m)
    (total : D = (if D%2=0 then 512 else 511)+60*((n:Int)+m)+2*(n*(r+1)+m*r)) :
    Strip (bank D r n m) B (-58) (-14) (512*((n:Int)+m+1)) D := by
  have a := parity_ok B D hi
  have b := (twoRuns_ok B r lo cap n m pos).translate 512
  rw [show (512:Int)+64=576 by decide] at b
  have c := a.append b
  rw [show 512+512*((n:Int)+m)=512*((n:Int)+m+1) by omega,← Int.add_assoc,← total] at c
  exact c

end CA.Wire
