import Slots
import PairWindows

/-! Exact recovery of a bit from a bank of bare Rule 90 memory lines.
Only already written bits affect a read. Histories may include future
writes in any order. The valid, end and data bits use the same theorem. -/
namespace CA.Echo.Bank
open Diagonal.Pair.Echo

/-- A possible past write from any row up to n on the selected bank. -/
def Origin (m L s n w : Nat) : Prop :=
  ∃ k i, i < s+2*k ∧ k ≤ n ∧ start m k % 3 = start m n % 3 ∧ slot m L k i = w

/-- No duplicate slots, and every write before the read belongs to the bank. -/
def History (m L s n q : Nat) (writes : List Nat) : Prop :=
  writes.Nodup ∧ ∀ w ∈ writes, w < q → Origin m L s n w

private theorem fold_match (writes : List Nat) (j q : Nat) (nd : writes.Nodup)
    (unique : ∀ w ∈ writes, tap q w = true ↔ w=j) :
    echo writes q = true ↔ j ∈ writes := by
  unfold echo
  induction writes with
  | nil => simp [fold]
  | cons w ws ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
    have a := unique w (by simp)
    have b := ih tail (fun m hm => unique m (by simp [hm]))
    rw [fold,List.mem_cons]
    by_cases same : w=j
    · subst w
      have absent : fold ws (tap q) = false := by
        cases e : fold ws (tap q)
        · rfl
        exact (outside (b.mp e)).elim
      rw [a.mpr rfl,absent]
      exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
    · have absent : tap q w = false := by
        cases e : tap q w
        · rfl
        exact (same (a.mp e)).elim
      rw [absent,Bool.false_xor]
      exact b.trans ⟨Or.inr,fun g => g.resolve_left (Ne.symm same)⟩

/-- Exact bit at every sampled residue in the acquisition window,
including the wait for the first symbol. -/
theorem read {m L s n j : Nat} {writes : List Nat}
    (big : 8*(2*L+3*(s+4))+1 ≤ 2^m) (p : L%3=0)
    (past : History m L s n (j+start m n) writes)
    (lo : start m n ≤ j) (hi : 4*j ≤ 5*start m n) (res : j%3=start m n%3) :
    echo writes (j+start m n) = true ↔ j ∈ writes := by
  apply fold_match writes _ _ past.1
  intro w hw
  rw [tap_spec]
  have pos : 0 < start m n := Nat.two_pow_pos _
  by_cases old : w < j+start m n
  · obtain ⟨k,i,ok,earlier,bank,eq⟩ := past.2 w hw old
    rw [←eq,recover big p ok earlier bank lo hi res]
    have age : slot m L k i < j+start m n := by omega
    constructor
    · intro h; exact h.2.2
    · intro h
      refine ⟨age,?_,h⟩
      by_cases same : k=n
      · exact same
      have := CA.Echo.earlier big ok (show k<n by omega)
      omega
  · constructor
    · intro h; exact (old h.1).elim
    · intro e; omega

/-- Sampled at the scheduled cell, the echo is its chosen Boolean
value. In particular omitted writes are recovered as zero. -/
theorem symbol {m L s n i : Nat} {writes : List Nat}
    (big : 8*(2*L+3*(s+4))+1 ≤ 2^m) (p : L%3=0)
    (ok : i < s+2*n)
    (past : History m L s n (slot m L n i+start m n) writes)
    (b : Bool) (value : slot m L n i ∈ writes ↔ b = true) :
    echo writes (slot m L n i+start m n) = b := by
  have f := fits big n i ok
  apply Bool.eq_iff_iff.mpr
  exact (read big p past f.1 (by omega) (phase p n i)).trans value

/-- A physical bit line shows the code for the selected symbol at the
last two sample positions in the slot. -/
theorem sample {m L s n i : Nat} {writes : List Nat}
    (big : 8*(2*L+3*(s+4))+1 ≤ 2^m) (p : L%3=0)
    (ok : i < s+2*n)
    (past : History m L s n (slot m L n i+start m n) writes)
    (b : Bool) (value : slot m L n i ∈ writes ↔ b = true)
    (k : Nat) (hk : 2 ≤ k) (x : Int)
    (xl : 1-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)) :
    let q := slot m L n i + start m n
    field k writes (q*2^k-1) x x = b ∧
    field k writes (q*2^k-2) x x = (b && decide (x%4=2 ∨ x%4=3)) := by
  have pos : 0 < start m n := Nat.two_pow_pos _
  have a := probe k hk writes (slot m L n i + start m n) (by omega) x xl xr
  rw [symbol big p ok past b value] at a
  exact a

/-- A trace of completed rows. At a read, the list can contain an
arbitrary selection of all valid writes in this bank. -/
def Records (m L s n : Nat) (data : Nat → Nat → Bool) (writes : List Nat) : Prop :=
  writes.Nodup ∧ ∀ w, w ∈ writes ↔
    ∃ k i, i < s+2*k ∧ k ≤ n ∧ start m k % 3 = start m n % 3 ∧
      data k i = true ∧ slot m L k i = w

theorem history {m L s n : Nat} {data : Nat → Nat → Bool} {writes : List Nat}
    (trace : Records m L s n data writes) (q : Nat) : History m L s n q writes := by
  refine ⟨trace.1,?_⟩
  intro w hw _
  obtain ⟨k,i,ok,age,bank,_,eq⟩ := (trace.2 w).mp hw
  exact ⟨k,i,ok,age,bank,eq⟩

/-- All probes on the prescribed residue before the row give zero. -/
theorem wait_zero {m L s n j : Nat} {data : Nat → Nat → Bool} {writes : List Nat}
    (big : 8*(2*L+3*(s+4))+1 ≤ 2^m) (p : L%3=0)
    (trace : Records m L s n data writes)
    (lo : start m n ≤ j) (before : j < slot m L n 0) (res : j%3=start m n%3) :
    echo writes (j+start m n) = false := by
  have hi : 4*j ≤ 5*start m n := by
    have h := room big n
    rw [Nat.succ_mul (n+1) L] at h
    unfold slot at before
    omega
  cases e : echo writes (j+start m n)
  · rfl
  have hit := (read big p (history trace _) lo hi res).mp e
  obtain ⟨k,i,ok,age,_,_,eq⟩ := (trace.2 j).mp hit
  rcases Nat.eq_or_lt_of_le age with same|older
  · subst k; unfold slot at before eq; omega
  have := earlier big ok older
  omega

theorem selected {m L s n i : Nat} {data : Nat → Nat → Bool} {writes : List Nat}
    (big : 8*(2*L+3*(s+4))+1 ≤ 2^m) (ok : i < s+2*n)
    (trace : Records m L s n data writes) :
    slot m L n i ∈ writes ↔ data n i = true := by
  rw [trace.2]
  constructor
  · rintro ⟨k,j,safe,age,_,on,eq⟩
    rcases Nat.eq_or_lt_of_le age with same|older
    · subst k
      have eq' : j=i := by unfold slot at eq; omega
      exact eq' ▸ on
    have := earlier big safe older
    have lo := (fits big _ _ ok).1
    omega
  · intro on
    exact ⟨n,i,ok,Nat.le_refl _,rfl,on,rfl⟩

/-- Full logical read, without a per-bit correctness premise. -/
theorem recover_bit {m L s n i : Nat} {data : Nat → Nat → Bool} {writes : List Nat}
    (big : 8*(2*L+3*(s+4))+1 ≤ 2^m) (p : L%3=0)
    (trace : Records m L s n data writes) (ok : i < s+2*n) :
    echo writes (slot m L n i+start m n) = data n i :=
  symbol big p ok (history trace _) _ (selected big ok trace)

theorem recover_probe {m L s n i : Nat} {data : Nat → Nat → Bool} {writes : List Nat}
    (big : 8*(2*L+3*(s+4))+1 ≤ 2^m) (p : L%3=0)
    (trace : Records m L s n data writes) (ok : i < s+2*n)
    (k : Nat) (hk : 2 ≤ k) (x : Int)
    (xl : 1-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)) :
    let q := slot m L n i + start m n
    field k writes (q*2^k-1) x x = data n i ∧
    field k writes (q*2^k-2) x x = (data n i && decide (x%4=2 ∨ x%4=3)) :=
  sample big p ok (history trace _) _ (selected big ok trace) k hk x xl xr

theorem same_bank {m L s n : Nat} {data : Nat → Nat → Bool} {writes : List Nat}
    (p : L%3=0) (trace : Records m L s n data writes) (w : Nat) (hw : w ∈ writes) :
    w%3 = start m n % 3 := by
  obtain ⟨r,i,_,_,bank,_,rfl⟩ := (trace.2 w).mp hw
  exact (phase p r i).trans bank

theorem quiet_write {m L s n : Nat} {data : Nat → Nat → Bool} {writes : List Nat}
    (p : L%3=0) (trace : Records m L s n data writes)
    (k : Nat) (hk : 1 ≤ k) (h d : Nat) (hh : 0<h) (res : h%3=start m n%3)
    (hd : 0<d) (bound : d ≤ 2^k) (x : Int)
    (xl : 1-(↑(2^k : Nat) : Int) < x) (xr : x < (↑(2^k : Nat) : Int)) :
    field k writes (h*2^k-d) x x = false :=
  quiet_mod _ hk _ _ _ hh hd bound
    (fun w hw _ => (same_bank p trace w hw).trans res.symm) x xl xr

#print axioms read
#print axioms wait_zero
#print axioms recover_bit
#print axioms recover_probe
#print axioms quiet_write
end CA.Echo.Bank
