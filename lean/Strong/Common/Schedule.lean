import Epoch

/-! A complete open-port bank schedule. A bank reads every eligible
residue, even when its reply will be ignored by the controller. The
clock writes just once, at slot zero, and reads every positive slot. -/
namespace CA.Echo.Port

open Bank Diagonal.Pair.Echo

structure Setup where
  r : Nat
  host : r ∈ [453,461]
  k : Nat
  exp : 2 ≤ k
  size : 32 ≤ 2^k
  u : Int
  off : u%4=0
  lo : 1-(↑(2^k : Nat) : Int)<u-16
  hi : u+16<(↑(2^k : Nat) : Int)

/-- At a probe the far-side packet is active low. -/
def sense (z : Setup) (W A : Stream) (q : Nat) :=
  !(result z.r z.k z.u W A q)

theorem sense_eq (z : Setup) (W A : Stream) (ok : Allowed W A)
    (q : Nat) (hq : 0<q) (listen : A q = true) :
    sense z W A q = echo (history W q) q := by
  rw [sense,sampled z.r z.host z.k z.exp z.size W A ok z.u z.off z.lo z.hi q hq]
  simp [reply,listen]

private theorem ext_ordered {a b : List Nat} (ha : a.Pairwise (· > ·))
    (hb : b.Pairwise (· > ·)) (same : ∀ w, w∈a ↔ w∈b) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons x xs => have := same x; simp at this
  | cons x xs ih =>
    cases b with
    | nil => have := same x; simp at this
    | cons y ys =>
      obtain ⟨a1,a2⟩ := List.pairwise_cons.mp ha
      obtain ⟨b1,b2⟩ := List.pairwise_cons.mp hb
      have xy : x ≤ y := by
        rcases List.mem_cons.mp ((same x).mp (by simp)) with eq | lt
        · omega
        have := b1 x lt
        omega
      have yx : y ≤ x := by
        rcases List.mem_cons.mp ((same y).mpr (by simp)) with eq | lt
        · omega
        have := a1 y lt
        omega
      have eq : y=x := by omega
      subst y
      congr 1
      apply ih a2 b2
      intro w
      by_cases e : w=x
      · subst w
        exact ⟨fun u => (Nat.lt_irrefl _ (a1 x u)).elim,
          fun u => (Nat.lt_irrefl _ (b1 x u)).elim⟩
      simpa only [List.mem_cons,e,false_or] using same w

def clockWrite : Stream := fun q => decide (q=0)
def clockRead : Stream := fun q => decide (0<q)

theorem clock_ok : Allowed clockWrite clockRead := by
  constructor
  · rfl
  intro h hh
  have a : h=0 := of_decide_eq_true hh
  subst h
  exact ⟨rfl,fun m hm => by omega⟩

theorem dyadic (z : Setup) (q : Nat) (hq : 0<q) :
    sense z clockWrite clockRead q = true ↔ Diagonal.Pair.Power q := by
  have one : history clockWrite q = [0] := by
    apply ext_ordered (history_order _ _) (by simp)
    intro w
    rw [in_history]
    simp only [clockWrite,decide_eq_true_eq,List.mem_singleton]
    omega
  rw [sense_eq z _ _ clock_ok q hq (decide_eq_true hq),one,echo,fold,fold,
    Bool.xor_false,tap_spec,Nat.sub_zero]
  exact ⟨And.right,fun e => ⟨hq,e⟩⟩

/-- The canonical stream is computable from a finite prefix of the rows.
It specifies the intended trace, not a controller instruction. -/
def writes (m L s c : Nat) (bits : Data) : Stream :=
  fun q => decide (q ∈ gather m L s c bits (q+1))

def listens (c : Nat) : Stream := fun q => decide (0<q ∧ q%3=(2*c)%3)

private theorem generation_bound (m n : Nat) : n < start m n := by
  induction n with
  | zero => exact Nat.two_pow_pos _
  | succ n ih => rw [double]; omega

theorem writes_iff (m L s c : Nat) (bits : Data) (q : Nat) :
    writes m L s c bits q = true ↔
      ∃ n i, i<s+2*n ∧ start m n%3=c ∧ bits n i=true ∧ slot m L n i=q := by
  rw [writes,decide_eq_true_eq,gather_mem]
  constructor
  · rintro ⟨n,i,ok,_,bank,on,e⟩
    exact ⟨n,i,ok,bank,on,e⟩
  · rintro ⟨n,i,ok,bank,on,e⟩
    have := generation_bound m n
    unfold slot at e
    exact ⟨n,i,ok,by omega,bank,on,e⟩

theorem bank_ok (m L s c : Nat) (p : L%3=0) (bits : Data) :
    Allowed (writes m L s c bits) (listens c) := by
  constructor
  · simp [listens]
  intro h hh
  obtain ⟨n,i,_,bank,_,e⟩ := (writes_iff _ _ _ _ _ h).mp hh
  have res : h%3=c := by rw [←e,phase p,bank]
  constructor
  · have alt := power_phase (m+n)
    unfold start at bank
    unfold listens
    apply decide_eq_false
    split at alt <;> omega
  · intro w _ hw
    obtain ⟨k,j,_,past,_,eq⟩ := (writes_iff _ _ _ _ _ w).mp hw
    rw [←eq,phase p,past,res]

theorem stored {m L s : Nat} (big : 8*(2*L+3*(s+4))+1 ≤ 2^m) (bits : Data)
    (n q : Nat) (lo : 2*start m n ≤ q) (hi : q ≤ 4*start m n) :
    history (writes m L s (start m n%3) bits) q = archive m L s n bits := by
  apply ext_ordered (history_order _ _) (gather_order big _ _ _)
  intro w
  rw [in_history,writes_iff,gather_mem]
  constructor
  · rintro ⟨age,k,i,ok,bank,on,e⟩
    have early : k ≤ n := by
      by_cases same : k=n+1
      · subst k; exact (bank_swap m n bank).elim
      by_cases far : n+2 ≤ k
      · have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+(n+2) ≤ m+k by omega)
        change start m (n+2) ≤ start m k at a
        rw [double,double] at a
        unfold slot at e
        omega
      omega
    exact ⟨k,i,ok,by omega,bank,on,e⟩
  · rintro ⟨k,i,ok,early,bank,on,e⟩
    have past := earlier big ok (show k<n+1 by omega)
    rw [double] at past
    exact ⟨by omega,k,i,ok,bank,on,e⟩

def sample (z : Setup) (m L s n : Nat) (bits : Data) (q : Nat) :=
  let c := start m n%3
  sense z (writes m L s c bits) (listens c) q

theorem sample_eq (z : Setup) {m L s : Nat} (big : 8*(2*L+3*(s+4))+1 ≤ 2^m)
    (p : L%3=0) (bits : Data) (n q : Nat)
    (lo : 2*start m n ≤ q) (hi : q ≤ 4*start m n)
    (phase : q%3=(2*start m n)%3) :
    sample z m L s n bits q = echo (archive m L s n bits) q := by
  have pos := generation_bound m n
  have hq : 0<q := by omega
  have active : listens (start m n%3) q = true := by
    apply decide_eq_true
    omega
  unfold sample
  rw [sense_eq z _ _ (bank_ok _ _ _ _ p _) q hq active,stored big bits n q lo hi]

theorem symbol (z : Setup) {m L s : Nat} (big : 8*(2*L+3*(s+4))+1 ≤ 2^m)
    (p : L%3=0) (bits : Data) (n i : Nat) (ok : i < s+2*n) :
    sample z m L s n bits (slot m L n i + start m n) = bits n i := by
  have f := fits big n i ok
  have a := phase (m:=m) p n i
  rw [sample_eq z big p bits n _ (by omega) (by omega) (by omega),read_archive big p bits n i ok]

theorem waiting (z : Setup) {m L s : Nat} (big : 8*(2*L+3*(s+4))+1 ≤ 2^m)
    (p : L%3=0) (bits : Data) (n j : Nat) (lo : start m n ≤ j)
    (hi : j < slot m L n 0) (res : j%3 = start m n%3) :
    sample z m L s n bits (j+start m n) = false := by
  have a := room big n
  rw [Nat.succ_mul (n+1) L] at a
  have h : j+start m n ≤ 4*start m n := by unfold slot at hi; omega
  rw [sample_eq z big p bits n _ (by omega) h (by omega)]
  exact wait_zero big p (canonical big bits n) lo hi res

#print axioms dyadic
#print axioms stored
#print axioms sample_eq
#print axioms symbol
#print axioms waiting
end CA.Echo.Port
