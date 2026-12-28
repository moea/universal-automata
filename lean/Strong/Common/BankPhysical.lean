import Archive
import Interface

/-! Physical reads from canonical histories in either host. The outgoing
line agrees everywhere with the unprobed line at the end of the read. -/
namespace CA.Echo.Bank
open Diagonal.Pair.Echo

def view (p : C) (s : Int) : C := fun x y => p (x-20+s) (y-20+s)

private theorem view_step (r : Nat) (p : C) (s : Int) :
    (Rule.ofNat r).ca.step (view p s) = view ((Rule.ofNat r).ca.step p) s := by
  funext x y
  unfold view
  rw [Rule.step_eq,Rule.step_eq]
  congr 1 <;> congr 1 <;> omega

theorem view_run (r t : Nat) (p : C) (s : Int) :
    run r t (view p s) = view (run r t p) s := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    change run r t ((Rule.ofNat r).ca.step (view p s)) =
      view (run r t ((Rule.ofNat r).ca.step p)) s
    rw [view_step,ih]

private theorem no_fire (k : Nat) (ws : List Nat) (t : Nat)
    (past : ∀ w ∈ ws, w*2^k < t) : fire k ws t = false := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have lt := past w (by simp)
    change (decide (w*2^k=t) ^^ fire k ws t) = false
    rw [decide_eq_false (by omega),ih (fun m hm => past m (by simp [hm]))]
    rfl

theorem free (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 1 ≤ k)
    (ws : List Nat) (t d : Nat) (past : ∀ w ∈ ws, w*2^k ≤ t) (s : Int) :
    run r (2*d) (slice k ws t s) = slice k ws (t+d) s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.mul_succ]
    rw [show run r (2*d+2) (slice k ws t s) = run r 2 (run r (2*d) (slice k ws t s)) from iter_add _ _ _ _]
    change run r 2 (run r (2*d) (slice k ws t s)) = _
    rw [ih]
    change run r 2 (view (field k ws (t+d)) s) = view (field k ws (t+d+1)) s
    rw [view_run]
    have clear := no_fire k ws (t+d+1) (fun w hw => by have := past w hw; omega)
    congr 1
    funext x y
    rw [evolve r hr k hk ws (t+d) x y,clear]
    simp [run]

theorem archive_old {m L s : Nat} (big : 2*(2*L+3*(s+4))+1 ≤ 2^m)
    (bits : Data) (n i : Nat) (k : Nat) (hk : 2 ≤ k) :
    ∀ w ∈ archive m L s n bits, w*2^k ≤ (slot m L n i + start m n)*2^k-2 := by
  intro w hw
  have age := past_start big (start m n % 3) bits (n+1) w hw
  rw [double] at age
  have pre : w+1 ≤ slot m L n i + start m n := by unfold slot; omega
  have q := Nat.mul_le_mul_right (2^k) pre
  rw [Nat.succ_mul] at q
  have min : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
  omega

theorem read_line (r : Nat) (hr : r ∈ [453,461]) {m L s : Nat}
    (big : 2*(2*L+3*(s+4))+1 ≤ 2^m) (p : L%3=0)
    (bits : Data) (n i : Nat) (ok : i < s+2*n) (k : Nat) (hk : 2 ≤ k)
    (u : Int) (hu : u%4=0)
    (xl : 1-(↑(2^k : Nat) : Int) < u-16) (xr : u+16 < (↑(2^k : Nat) : Int)) :
    let q := slot m L n i + start m n
    let ws := archive m L s n bits
    run r 14 (mix (slice k ws (q*2^k-2) u) (live CA.Echo.probe)) =
      mix (slice k ws (q*2^k+5) u) (if bits n i then dark else live through) := by
  intro q ws
  have pos : 0 < start m n := Nat.two_pow_pos _
  have hq : 0 < q := by unfold q; omega
  have size : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
  have ample := Nat.mul_le_mul_right (2^k) (show 1 ≤ q by omega)
  rw [Nat.one_mul] at ample
  have film := physicalRead r hr k hk ws q hq u hu xl xr
  have roll : run r 14 (slice k ws (q*2^k-2) u) = slice k ws (q*2^k+5) u := by
    have move := free r hr k (by omega) ws (q*2^k-2) 7 (archive_old big bits n i k hk) u
    rw [show q*2^k-2+7=q*2^k+5 by omega] at move
    exact move
  have val : echo ws q = bits n i := read_archive big p bits n i ok
  dsimp only at film
  rw [film,roll,val]

#print axioms read_line
end CA.Echo.Bank

namespace CA.Echo.Bank
open Diagonal.Pair.Echo
open Sparse461

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem mark_packed : ∀ i j : Fin 40,
    mark.testBit (j.val*40+i.val) =
      (decide (i.val=j.val) && decide (i.val=20 ∨ i.val=21)) := by decide +kernel

theorem mark_spec (x y : Int) : live mark x y =
    (decide (x=y) && decide (x=20 ∨ x=21)) := by
  simp only [live,pic,Sparse461.fill,Bool.false_eq_true,ite_false,Nat.xor_zero,cellAt]
  split
  · rw [mark_packed ⟨x.toNat,by omega⟩ ⟨y.toNat,by omega⟩]
    simp only
    congr 1 <;> apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq] <;> omega
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.false_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨False.elim,fun _ => by omega⟩

theorem append_mark (k : Nat) (hk : 1 ≤ k) (ws : List Nat) (h : Nat) :
    mix (slice k ws (h*2^k) 0) (live mark) = slice k (h::ws) (h*2^k) 0 := by
  funext x y
  rw [mix,mark_spec]
  by_cases eq : x=y
  · subst y
    have fresh : Diagonal.Pair.clock 0 (x-20+0) = decide (x=20 ∨ x=21) := by
      unfold Diagonal.Pair.clock Diagonal.Pair.line Diagonal.Pair.bits
      simp only [iter,Diagonal.Pair.seed]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      omega
    unfold slice
    rw [superpose k ws _ hk,superpose k (h::ws) _ hk,fold]
    simp only [Nat.le_refl,ite_true,Nat.sub_self,fresh]
    exact Bool.xor_comm _ _
  · rw [slice_off _ _ _ _ x y eq,slice_off _ _ _ _ x y eq,decide_eq_false eq]
    rfl

theorem write_line (r : Nat) (hr : r ∈ [453,461]) {m L s : Nat}
    (big : 2*(2*L+3*(s+4))+1 ≤ 2^m) (p : L%3=0)
    (bits : Data) (n i : Nat) (k : Nat) (hk : 1 ≤ k) (room : 32 ≤ 2^k) :
    let h := slot m L n i
    let input := slice k (prior m L s n i bits) (h*2^k-4) 0
    run r 8 (mix input (if bits n i then live (top ||| bottom) else dark)) =
      slice k (prior m L s n (i+1) bits) (h*2^k) 0 := by
  intro h input
  let ws := prior m L s n i bits
  have hh : 0<h := by
    have a : 0 < start m n := Nat.two_pow_pos _
    unfold h slot
    omega
  have ample := Nat.mul_le_mul_right (2^k) (show 1 ≤ h by omega)
  rw [Nat.one_mul] at ample
  have phase := prior_old big p bits n i
  have past : ∀ w ∈ ws, w*2^k ≤ h*2^k-4 := by
    intro w hw
    have a := Nat.mul_le_mul_right (2^k) (show w+1 ≤ h from (phase w hw).1)
    rw [Nat.succ_mul] at a
    omega
  have roll : run r 8 input = slice k ws (h*2^k) 0 := by
    have f := free r hr k hk ws (h*2^k-4) 4 past 0
    rw [Nat.sub_add_cancel (by omega : 4 ≤ h*2^k)] at f
    exact f
  have film : run r 8 (mix input (live (top ||| bottom))) = mix (run r 8 input) (live mark) :=
    physicalWrite r hr k hk room ws h hh (fun w hw _ => (phase w hw).2)
  rw [prior_next]
  cases a : bits n i
  · simp only [Bool.false_eq_true,ite_false,mix_zero]
    exact roll
  · simp only [ite_true]
    rw [film,roll,append_mark k hk]

#print axioms write_line
end CA.Echo.Bank
