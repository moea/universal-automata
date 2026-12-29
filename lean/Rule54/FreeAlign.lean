import FreeClock

/-! At a grouped instant, exclude collisions and eastward travel. At least
one train end must lie on a moving word. This makes the front stationary,
which forces *both* ends into the same gap, fixing the train exactly. -/
namespace Detector.Unrestricted
open Rule54 Rule54Lean Manifest Program

private theorem nonblank {u v w : Nibble} {b : Bool}
    (h : frontTest b u v w = true) : u ≠ 13 ∨ v ≠ 13 := by
  by_cases hu : u = 13
  · subst u
    right; intro e; subst v
    cases b <;> simp [frontTest] at h
  · exact .inl hu

private theorem nonether {v : Nibble} (h : v.getLsbD 2 = false) : v ≠ 13 := by
  intro e; rw [e] at h; contradiction

private theorem from_front {x : BRow} {q r : Int} {b : Bool}
    (h : frontTest b (x q) (x (q+1)) (x (q+2)) = true)
    (bg : ∀ i, x i ≠ 13 → Near r i) : Near (r+1) q := by
  rcases nonblank h with f|f
  · obtain ⟨j,l,u⟩ := bg q f
    exact ⟨j,by omega,by omega⟩
  · obtain ⟨j,l,u⟩ := bg (q+1) f
    exact ⟨j,by omega,by omega⟩

private theorem eastNear {x : BRow} (bg : quiet x 4096) (a : Int) (w : Word)
    {i : Int} (h : (fly x a (Manifest.east w) i).getLsbD 2 = false) :
    Near 4096 i := by
  unfold fly at h
  split at h
  · cases e : (Manifest.east w)[(i-a).toNat]? with
    | none => rw [e] at h; contradiction
    | some v =>
      have hv := east_bit false w v (List.mem_of_getElem? e)
      rw [e] at h
      exact Bool.noConfusion (hv.symm.trans h)
  · exact near_of_quiet (by decide) bg (nonether h)

private theorem anchored {x : BRow} {a q i : Int} {w : Word} {b : Bool}
    (bg : quiet x 4096) (len : w.length ≤ 9997) (h : GroupHit (fly x a w) q i b) :
    w.length = 9997 ∧ a = i ∧ Near 4097 q ∧
    frontTest b (x q) (x (q+1)) (x (q+2)) = true := by
  have l := h.whereLeft
  have u := h.whereRight
  unfold gap at l u
  have motion : a ≤ i+9996 ∧ i < a+w.length := by
    apply Classical.byContradiction
    intro ne
    have f := h.lead
    have g := h.tail
    rw [fly,if_neg (by omega)] at f g
    exact apart (near_of_quiet (by decide) bg (nonether f))
      (near_of_quiet (by decide) bg (nonether g)) (by omega) (by unfold Layout.P; omega)
  have front := h.front
  rw [fly,if_neg (by omega),fly,if_neg (by omega),fly,if_neg (by omega)] at front
  have near : Near 4097 q := from_front front (fun _ n => near_of_quiet (by decide) bg n)
  obtain ⟨k,kl,ku⟩ := near
  have start := inside_flight (bg k i (by omega) (by simp only [origin,Layout.P] at *; omega)) h.lead
  have stop := inside_flight (bg k (i+9996) (by omega) (by simp only [origin,Layout.P] at *; omega)) h.tail
  exact ⟨by omega,by omega,⟨k,kl,ku⟩,front⟩

def localFront (w : Word) (b : Bool) (d : Int) :=
  let x := Track.solo 0 w
  frontTest b (x d) (x (d+1)) (x (d+2))

/-- These tests start two digits before the station
and include the five-digit displacement of a record. -/
private def check (w : Word) (ok : Bool) : Bool :=
  (List.range (w.length+2)).all fun i =>
    let d := (i:Int)-2
    !(localFront w true d) && (!(localFront w false d) || (ok && i == 2))

private theorem verified (s : Int → Word) (L R k : Int) (a : Intact s L R)
    (lo : L ≤ k) (hi : k < R) : check (s k) (decide (L=k)) = true := by
  by_cases e : L=k
  · subst k; rw [a.2.1,decide_eq_true rfl]; decide +kernel
  rw [decide_eq_false e]
  rcases a.2.2 k (by omega) hi with blank | ⟨m,mark⟩
  · rw [blank]; decide +kernel
  · rw [mark,Checkpoint.markWord]
    cases m.bit <;> cases m.bumped <;> decide +kernel

private theorem identifies {w : Word} {ok b : Bool} {d : Int} (c : check w ok = true)
    (h : localFront w b d = true) : ok=true ∧ b=false ∧ d=0 := by
  have bound : -2 ≤ d ∧ d < (w.length:Int) := by
    unfold localFront at h
    rcases nonblank h with h|h
    · have := Track.solo_nonether _ _ _ h; omega
    · have := Track.solo_nonether _ _ _ h; omega
  have t := List.all_eq_true.mp c (d+2).toNat (List.mem_range.mpr (by omega))
  rw [show ((d+2).toNat:Int)-2=d by omega] at t
  cases b <;> simp [h] at t ⊢
  exact ⟨t.2.1, by omega⟩

theorem site (s : Int → Word) (g : Grid.Parked s) {k i : Int}
    (lo : origin k - 4100 ≤ i) (hi : i ≤ origin k + 4100) :
    Grid.row s i = Track.solo 0 (s k) (i-origin k) := by
  rw [Grid.near_site s g k _ (by simp only [Grid.origin,Grid.P,Layout.P,origin] at *; omega)
    (by simp only [Grid.origin,Grid.P,Layout.P,origin] at *; omega)]
  simp only [Track.solo,paint,Grid.origin,Grid.P,origin,Int.sub_zero]
  split <;> rename_i h
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]

private theorem frontSite {s : Int → Word} {k q : Int} {b : Bool} (g : Grid.Parked s)
    (l : origin k - 4097 ≤ q) (u : q ≤ origin k + 4097)
    (h : frontTest b (Grid.row s q) (Grid.row s (q+1)) (Grid.row s (q+2)) = true) :
    localFront (s k) b (q-origin k) = true := by
  rw [site s g (k:=k) (by omega) (by omega),
      site s g (k:=k) (i:=q+1) (by omega) (by omega),
      site s g (k:=k) (i:=q+2) (by omega) (by omega),
      show q+1-origin k = q-origin k+1 by omega,show q+2-origin k = q-origin k+2 by omega] at h
  exact h

theorem soundGrouped {u x q i b} (v : bank.View u x) (h : GroupHit x q i b) :
    ∃ n, signal (Bank.pop u n) := by
  have l := h.whereLeft
  have r := h.whereRight
  unfold gap at l r
  cases v with
  | localStep bg nt =>
    have near := from_front h.front (fun _ e => collision_near bg nt e)
    obtain ⟨j,lo,hi⟩ := collision_near bg nt (nonether h.lead)
    exact (apart near (j:=i) ⟨j,by omega,by omega⟩ (by omega) (by unfold Layout.P; omega)).elim
  | eastward bg _ =>
    exact (apart (eastNear bg _ _ h.lead) (eastNear bg _ _ h.tail)
      (by omega) (by unfold Layout.P; omega)).elim
  | short bg len =>
    have := (anchored bg (by omega) h).1
    omega
  | @full x a bg incoming =>
    obtain ⟨n,L,R,one,c,lo,hi,⟨s,rfl,g,intact⟩,_⟩ := incoming
    obtain ⟨_,rfl,⟨k,kl,ku⟩,front⟩ := anchored bg (Nat.le_of_eq (train_shape 1249).1) h
    have bounds : L ≤ k ∧ k < R := by simp only [origin,Layout.P] at *; omega
    obtain ⟨e,rfl,d⟩ := identifies (verified s L R k intact bounds.1 bounds.2)
      (frontSite g kl ku front)
    have ek : L=k := of_decide_eq_true e
    subst k
    have eq : q = origin L := by omega
    subst q
    have mark := h.phase rfl
    rw [fly,if_neg (by unfold reach Layout.P; omega)] at mark
    have j := intact.1 (L-106009) (by omega)
    rw [Grid.row,show (origin L-reach+2)/Grid.P=L-106009 by
          simp only [origin,reach,Grid.P,Layout.P]; omega,
        show (origin L-reach+2)%Grid.P=2 by simp only [origin,reach,Grid.P,Layout.P]; omega,j] at mark
    exact ⟨n,(FreePhase.marker c).mp mark,one⟩

end Detector.Unrestricted
