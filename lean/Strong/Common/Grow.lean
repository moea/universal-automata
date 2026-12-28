import Universal.Bend

/-! A diagonal strip which grows from a finite seed in either blinking rule.
After two ticks the middle line extends by one diagonal site at each end,
and each outer line fills the preceding length of the middle line. -/
namespace CA.Diagonal

def site (a b v : Int) : Bool :=
  decide ((v = 0 ∧ 0 ≤ a ∧ 0 ≤ b) ∨ ((v = 2 ∨ v = -2) ∧ 2 ≤ a ∧ 2 ≤ b))

def strip (r : Int) : Config Bool := fun x y =>
  site (2*r+x+y) (2*r-x-y) (x-y)

def patch (a b v : Int) : Config Bool := fun i j =>
  site (a+i+j) (b-i-j) (v+i-j)

def trial (n : Nat) (a b v : Int) : Prop :=
  (a = 4 ∨ b = 4) →
  (a = 4 ∨ a = -3 ∨ v = -5 ∨ v = 5 ∨ a%2 = v%2) → (b = 4 ∨ b = -3 ∨ v = -5 ∨ v = 5 ∨ b%2 = v%2) →
  iter (Rule.ofNat n).ca.step 2 (patch a b v) 0 0 = site (a+2) (b+2) v

instance (n : Nat) (a b v : Int) : Decidable (trial n a b v) := by
  unfold trial
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check : ∀ n ∈ [453,461], ∀ i j : Fin 8, ∀ k : Fin 11,
    trial n (i.val-3 : Int) (j.val-3 : Int) (k.val-5 : Int) := by
  decide +kernel

def clip (a : Int) := max (-3) (min 4 a)
def cross (v : Int) := max (-5) (min 5 v)

private theorem same (a b v i j : Int)
    (lo : -2 ≤ i+j) (hi : i+j ≤ 2) (up : -2 ≤ i-j) (dn : i-j ≤ 2) :
    site (a+i+j) (b-i-j) (v+i-j) =
    patch (clip a) (clip b) (cross v) i j := by
  unfold patch site clip cross
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem patch_eq (n : Nat) (c d : Config Bool) (x y : Int)
    (h : ∀ i j : Int, -2 ≤ i+j → i+j ≤ 2 → -2 ≤ i-j → i-j ≤ 2 →
      c (x+i) (y+j) = d i j) :
    iter (Rule.ofNat n).ca.step 2 c x y = iter (Rule.ofNat n).ca.step 2 d 0 0 := by
  have half (i j : Int) (a : -1 ≤ i+j) (b : i+j ≤ 1)
      (e : -1 ≤ i-j) (f : i-j ≤ 1) :
      (Rule.ofNat n).ca.step c (x+i) (y+j) = (Rule.ofNat n).ca.step d i j := by
    rw [Rule.step_eq,Rule.step_eq,Int.add_sub_assoc,Int.add_sub_assoc,Int.add_assoc,Int.add_assoc]
    congr 1 <;> apply h <;> omega
  change (Rule.ofNat n).ca.step ((Rule.ofNat n).ca.step c) x y =
    (Rule.ofNat n).ca.step ((Rule.ofNat n).ca.step d) 0 0
  rw [Rule.step_eq,Rule.step_eq _ ((Rule.ofNat n).ca.step d)]
  congr 1
  · simpa using half 0 0 (by decide) (by decide) (by decide) (by decide)
  · simpa [Int.sub_eq_add_neg] using half 0 (-1) (by decide) (by decide) (by decide) (by decide)
  · simpa using half 1 0 (by decide) (by decide) (by decide) (by decide)
  · simpa using half 0 1 (by decide) (by decide) (by decide) (by decide)
  · simpa [Int.sub_eq_add_neg] using half (-1) 0 (by decide) (by decide) (by decide) (by decide)

theorem grow (n : Nat) (hn : n ∈ [453,461]) (r : Int) (hr : 2 ≤ r) :
    iter (Rule.ofNat n).ca.step 2 (strip r) = strip (r+1) := by
  funext x y
  let a := 2*r+x+y
  let b := 2*r-x-y
  let v := x-y
  have h := check n hn ⟨(clip a+3).toNat,by unfold clip; omega⟩
    ⟨(clip b+3).toNat,by unfold clip; omega⟩ ⟨(cross v+5).toNat,by unfold cross; omega⟩
  simp only [show ((clip a+3).toNat : Int)-3 = clip a by unfold clip; omega,
    show ((clip b+3).toNat : Int)-3 = clip b by unfold clip; omega,
    show ((cross v+5).toNat : Int)-5 = cross v by unfold cross; omega] at h
  rw [patch_eq n _ (patch (clip a) (clip b) (cross v)) x y (by
    intro i j lo hi up dn
    unfold strip
    rw [show 2*r+(x+i)+(y+j)=a+i+j by unfold a; omega,
        show 2*r-(x+i)-(y+j)=b-i-j by unfold b; omega,
        show x+i-(y+j)=v+i-j by unfold v; omega]
    exact same _ _ _ _ _ lo hi up dn)]
  have result : iter (Rule.ofNat n).ca.step 2 (patch (clip a) (clip b) (cross v)) 0 0 =
      site (clip a+2) (clip b+2) (cross v) := by
    apply h <;> simp only [clip,a,b,cross,v] <;> omega
  rw [result]
  unfold strip site clip cross a b v
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem orbit (n : Nat) (hn : n ∈ [453,461]) (t : Nat) :
    iter (Rule.ofNat n).ca.step (2*t) (strip 2) = strip (2+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,iter_add,ih,grow n hn _ (by omega)]
    congr 1

#print axioms orbit
end CA.Diagonal
