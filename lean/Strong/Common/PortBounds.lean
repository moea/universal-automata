import PortTrace

/-! Isolation for a complete physical slot. Every live cell at a
diagonal cut lies on the memory or inside the indicated input or output
corridor. The memory alone can extend arbitrarily far along the line. -/
namespace CA.Echo.Port.Lead
open Gate.Assembly Diagonal.Pair.Echo
set_option maxHeartbeats 2000000

private theorem diagonal (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W : Stream) (q t : Nat) (x y : Int)
    (h : run r (2*t) (waiting k W q 4) x y = true) : x=y := by
  by_cases z : q=0
  · subst q
    rw [waiting_zero,empty r hr] at h
    contradiction
  have old : ∀ w ∈ history W q, w*2^k ≤ q*2^k-4 := by
    intro w hw
    have a := Nat.mul_le_mul_right (2^k) (show w+1 ≤ q from ((in_history _ _ _).mp hw).1)
    rw [Nat.succ_mul] at a
    omega
  unfold waiting at h
  rw [Bank.free r hr k (by omega) _ _ _ old] at h
  exact line k _ _ x y h

private theorem past_cone (r t : Nat) (p z : C) (x y : Int)
    (h : run r (2*t) p x y ≠ run r (2*t) z x y) :
    ∃ i j, Gate.Close (2*t) (x,y) (i,j) ∧ p i j ≠ z i j := by
  induction t generalizing x y with
  | zero => exact ⟨x,y,by simp [Gate.Close],h⟩
  | succ t ih =>
    have point : ∃ u v, Gate.Close 2 (x,y) (u,v) ∧
        run r (2*t) p u v ≠ run r (2*t) z u v := by
      apply Classical.byContradiction
      intro same
      apply h
      unfold run
      rw [Nat.mul_succ,iter_add,iter_add]
      apply Gate.light2
      intro u v close
      exact Classical.byContradiction fun ne => same ⟨u,v,close,ne⟩
    obtain ⟨u,v,uv,diff⟩ := point
    obtain ⟨i,j,ij,ne⟩ := ih u v diff
    exact ⟨i,j,by simp only [Gate.Close] at uv ij ⊢; omega,ne⟩

def zone (s : Int) (w a : Bool) (d e : Nat) (x y : Int) : Prop :=
  x = y ∨
    ((-max 32 (2*(d:Int)+6) ≤ x-y ∧ x-y ≤ max 32 (2*max (d:Int) (e:Int))) ∧
      ((w=true ∧ 22 ≤ x+y ∧ x+y ≤ 60) ∨
       (a=true ∧ 24+2*s ≤ x+y ∧ x+y ≤ 62+2*s)))

theorem center_bound (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W A : Stream) (q : Nat) (s : Int) (d e t : Nat)
    (ht : t ≤ 9) (x y : Int)
    (h : run r (2*t) (start k W A q s 4) x y = true) :
    zone s (W q) (A q) d e x y := by
  by_cases eq : x=y
  · exact .inl eq
  have ne : run r (2*t) (start k W A q s 4) x y ≠ run r (2*t) (waiting k W q 4) x y := by
    intro same
    exact eq (diagonal r hr k hk big W q t x y (same ▸ h))
  obtain ⟨i,j,c,diff⟩ := past_cone _ _ _ _ _ _ ne
  simp only [Gate.Close] at c
  have act : inbound s (-4) (W q) (A q) i j = true := by
    cases on : inbound s (-4) (W q) (A q) i j
    · apply False.elim
      apply diff
      change (waiting k W q 4 i j || inbound s (-4) (W q) (A q) i j) = _
      rw [on,Bool.or_false]
    · rfl
  right
  rcases Bool.or_eq_true_iff.mp act with p|b
  · have w := pair_support _ _ _ _ p
    exact ⟨by omega,.inl ⟨w.1,by omega,by omega⟩⟩
  · have a := beam_support _ _ _ _ _ b
    exact ⟨by omega,.inr ⟨a.1,by omega,by omega⟩⟩

theorem start_bound (k : Nat) (W A : Stream) (q : Nat) (s : Int)
    (d e t : Nat) (hd : t ≤ d)
    (x y : Int) (h : start k W A q s t x y = true) :
    zone s (W q) (A q) d e x y := by
  rcases Bool.or_eq_true_iff.mp h with l|a
  · exact .inl (line k _ _ x y l)
  right
  rcases Bool.or_eq_true_iff.mp a with p|b
  · have w := pair_support _ _ _ _ p
    exact ⟨by omega,.inl ⟨w.1,by omega,by omega⟩⟩
  · have g := beam_support _ _ _ _ _ b
    exact ⟨by omega,.inr ⟨g.1,by omega,by omega⟩⟩

theorem finish_bound (k : Nat) (W A : Stream) (q : Nat) (s : Int)
    (d e t : Nat) (he : t ≤ e)
    (x y : Int) (h : finish k W A q s t x y = true) :
    zone s (W q) (A q) d e x y := by
  rcases Bool.or_eq_true_iff.mp h with l|a
  · exact .inl (line k _ _ x y l)
  right
  have g := beam_support _ _ _ _ _ a
  have probe := (Bool.and_eq_true_iff.mp g.1).1
  exact ⟨by omega,.inr ⟨probe,by omega,by omega⟩⟩

theorem bounds (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W A : Stream) (ok : Allowed W A)
    (q : Nat) (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int))
    (d e : Nat) (hd : 4 ≤ d) (hi : d ≤ 2^k)
    (t : Nat) (ht : t ≤ d+e) (x y : Int)
    (h : film r k W A q s d t x y = true) :
    zone s (W q) (A q) d e x y := by
  unfold film at h
  by_cases early : t+4 ≤ d
  · have a := approach r hr k hk big W A ok q s (d-t) t (by omega) (by omega)
    rw [show d-t+t=d by omega] at a
    rw [a] at h
    exact start_bound k W A q s d e _ (by omega) _ _ h
  by_cases late : d+5 ≤ t
  · have a := slot r hr k hk big W A ok q s hs xl xr d (t-d) hd hi (by omega)
    rw [show d+(t-d)=t by omega] at a
    rw [a] at h
    exact finish_bound k W A q s d e _ (by omega) _ _ h
  have a := approach r hr k hk big W A ok q s 4 (d-4) (by omega) (by omega)
  rw [show 4+(d-4)=d by omega] at a
  have evolve : run r (2*t) (start k W A q s d) =
      run r (2*(t+4-d)) (run r (2*(d-4)) (start k W A q s d)) := by
    rw [show 2*t=2*(d-4)+2*(t+4-d) by omega]
    exact iter_add _ _ _ _
  rw [evolve,a] at h
  exact center_bound r hr k hk big W A q s d e _ (by omega) _ _ h

#print axioms bounds
end CA.Echo.Port.Lead
