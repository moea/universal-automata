import FreeSamples

/-! Recover the time and space residues from one quiet sample. The
front and the leading train end cannot occur on the background, so
their two backward cones account for the possible disturbances. -/
namespace Detector.Unrestricted
open Rule54 Rule54Lean Manifest Program

def Near (r i : Int) : Prop := ∃ j, origin j - r ≤ i ∧ i ≤ origin j + r

theorem apart {r i j : Int} (a : Near r i) (b : Near r j)
    (l : i+2*r < j) (h : j+2*r < i+Layout.P) : False := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  simp only [origin,Layout.P] at *
  omega

theorem near_of_quiet {x : BRow} {r i : Int} (pos : 0 ≤ r) (bg : quiet x r) (h : x i ≠ 13) :
    Near r i := by
  let j := i / Layout.P
  by_cases c : origin j + r < i
  · have hn : ¬i < origin (j+1) - r := fun e => h (bg j i c e)
    exact ⟨j+1,by omega,by
      simp only [j,origin,Layout.P]; omega⟩
  · exact ⟨j,by simp only [j,origin,Layout.P] at *; omega,by omega⟩

theorem collision_near {x : BRow} {n : Nat} {i : Int}
    (bg : quiet x 40010) (nt : n ≤ 131072) (h : ticks n x i ≠ 13) :
    Near 171082 i := by
  have fixed (m : Nat) : ticks m (fun _ => 13) = fun _ => 13 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [ticks, ih]; funext j; exact H_ether
  apply near_of_quiet (by decide) _ h
  intro j k l u
  have e : ticks n x k = ticks n (fun _ => 13) k :=
    ticks_local n _ _ _ fun v lo hi => bg j v (by omega) (by omega)
  rw [fixed] at e
  exact e

private def Split (x : BRow) :=
  ∃ a : Int, ∀ i, x i ≠ 13 → Near 171082 i ∨ (a ≤ i ∧ i < a + 9997)

private theorem flying {x : BRow} (bg : quiet x 4096) (a : Int) {w : Word}
    (len : w.length ≤ 9997) : Split (fly x a w) := by
  refine ⟨a, fun i h => ?_⟩
  unfold fly at h
  split at h
  · right; omega
  · obtain ⟨j,jl,jh⟩ := near_of_quiet (by decide) bg h
    exact Or.inl ⟨j,by omega,by omega⟩

private theorem coverage {u x} (v : bank.View u x) : Split x := by
  cases v with
  | localStep q n => exact ⟨0,fun _ h => Or.inl (collision_near q n h)⟩
  | eastward q l => exact flying q _ (by omega)
  | short q l => exact flying q _ (by omega)
  | full q _ => exact flying q _ (by rw [(train_shape 1249).1]; decide)

private def Clear (x : BRow) (i : Int) :=
  ∀ j, i - 6 ≤ 4*j → 4*j ≤ i + 8 → x j = 13

private theorem forced {x : BRow} (h : Split x) (X : Int)
    (f : ¬Clear x (X+3)) (l : ¬Clear x (X+4*gap-3)) :
    Clear x (X+Layout.P) := by
  obtain ⟨a,c⟩ := h
  apply Classical.byContradiction
  intro bad
  unfold Clear at f l bad
  simp only [Classical.not_forall] at f l bad
  obtain ⟨i,il,ih,ni⟩ := f
  obtain ⟨j,jl,jh,nj⟩ := l
  obtain ⟨k,kl,kh,nk⟩ := bad
  simp only [gap,Layout.P] at jl jh kl kh
  rcases c i ni with ci | ci <;> rcases c j nj with cj | cj
  · exact apart ci cj (by omega) (by unfold Layout.P; omega)
  · rcases c k nk with ck|ck
    · exact apart ci ck (by omega) (by unfold Layout.P; omega)
    · omega
  · rcases c k nk with ck|ck
    · exact apart ck cj (by omega) (by unfold Layout.P; omega)
    · omega
  · omega

private theorem cone (s : Nat) (r t : Row) (i j : Int)
    (h : ∀ d : Int, -(s:Int) ≤ d → d ≤ s → r (i+d) = t (j+d)) :
    steps s r i = steps s t j := by
  induction s generalizing i j with
  | zero => simpa using h 0 (by decide) (by decide)
  | succ s ih =>
    have eq (k : Int) (lo : -1 ≤ k) (hi : k ≤ 1) :
        steps s r (i+k) = steps s t (j+k) := by
      apply ih
      intro d a b
      rw [Int.add_assoc,Int.add_assoc]
      exact h _ (by omega) (by omega)
    rw [steps,steps,step,step,Int.sub_eq_add_neg,Int.sub_eq_add_neg,
        eq (-1) (by decide) (by decide),eq 1 (by decide) (by decide)]
    have m := eq 0 (by decide) (by decide)
    simp only [Int.add_zero] at m
    rw [m]

private def bgRow := ungroup (fun _ => 13)
private theorem compare {x : BRow} {s : Nat} {i : Int} (small : s < 4)
    (h : Clear x i) (m : Nat) (hm : m ≤ 6) :
    window (steps s (ungroup x)) i m = window (steps s bgRow) (i%4) m := by
  have eq (d : Int) (l : 0 ≤ d) (u : d < 6) :
      steps s (ungroup x) (i+d) = steps s bgRow (i%4+d) := by
    apply cone
    intro k lo hi
    unfold bgRow ungroup
    rw [h _ (by omega) (by omega),
      show (i+d+k)%4 = (i%4+d+k)%4 by omega]
  have go (n : Nat) (j : Int) (l : 0 ≤ j) (u : j+n ≤ 6) :
      window (steps s (ungroup x)) (i+j) n = window (steps s bgRow) (i%4+j) n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [window,window,eq _ l (by omega),Int.add_assoc,Int.add_assoc,ih _ (by omega) (by omega)]
  simpa using go m 0 (by decide) (by omega)

set_option maxHeartbeats 2000000 in
private theorem residues (s i : Fin 4) :
    let r := steps s bgRow
    window r i.val 6 ≠ [false,false,true,true,true,true] ∧
    window r i.val 5 ≠ [true,false,true,false,false] ∧
    (window r i.val 3 = [true,true,false] →
      (s.val=0 ∧ i.val=0) ∨ (s.val=2 ∧ i.val=2)) := by
  revert s i
  decide +kernel

theorem clock {u x X} {s : Nat} (v : bank.View u x) (small : s < 4)
    (m : Match (steps s (ungroup x)) X) :
    (s=0 ∧ X%4=0) ∨ (s=2 ∧ X%4=2) := by
  have calcAt (i : Int) := residues ⟨s,small⟩ ⟨(i%4).toNat,by omega⟩
  have f : ¬Clear x (X+3) := by
    intro h
    have e := m.front
    rw [compare small h 6 (by decide)] at e
    apply (calcAt (X+3)).1
    simpa only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (4:Int) ≠ 0))] using e
  have l : ¬Clear x (X+4*gap-3) := by
    intro h
    have e := m.lead
    rw [compare small h 5 (by decide)] at e
    apply (calcAt (X+4*gap-3)).2.1
    simpa only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (4:Int) ≠ 0))] using e
  have e := m.clock
  rw [compare small (forced (coverage v) X f l) 3 (by decide),
      show (X+Layout.P)%4=X%4 by unfold Layout.P; omega] at e
  have result := (calcAt X).2.2 (by
    simpa only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (4:Int) ≠ 0))] using e)
  dsimp only at result
  omega

end Detector.Unrestricted
