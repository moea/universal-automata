import TuringSim
import TuringCmd

/-! Scan the endmarked input, construct the linear register bound and
read individual bits. All routines start and end with the input head
on the left marker. Indexing beyond the word reads zero. -/
namespace Detector.TM
open Tracks

variable {n K d x B i : Nat} {w : List Bool} {v : Regs}

private def away : Input → Bool
  | .left => false
  | _ => true

private def moreBits : Input → Bool
  | .bit _ => true
  | _ => false

private def bit : Input → Bool
  | .bit b => b
  | _ => false

private def home (n : Nat) : Code n :=
  inputLoop away (Prog.io .left none)

private def count (n : Nat) : Code n :=
  inputLoop moreBits
    (Prog.seq (assign n 3 (.add 3 2)) (Prog.io .right none))

/-- Add the input length plus one c times. The multiplier is fixed in
the finite control, so the input does not have to encode any budget. -/
private def scale (n : Nat) : Nat → Code n
  | 0 => Prog.skip
  | c+1 => Prog.seq (scale n c) (Prog.seq (assign n 4 (.add 4 3)) (assign n 4 (.add 4 2)))

def init (n c : Nat) : Code n :=
  Prog.seq (assign n 2 .one) (Prog.seq (Prog.io .right none)
    (Prog.seq (count n) (Prog.seq (home n) (scale n (c+1)))))

private def seek (n x : Nat) : Code n :=
  repeatLess 5 (x+6) (Prog.seq (assign n 5 (.add 5 2)) (Prog.io .right none))

def lookup (n d x : Nat) : Code n :=
  Prog.seq (Prog.io .right none) (Prog.seq (seek n x)
    (Prog.seq (assign n 5 .zero)
      (Prog.seq (inputTest bit (assign n (d+6) .one) (assign n (d+6) .zero)) (home n))))

private theorem away_pos (w : List Bool) (i : Nat) : away (read w (i+1)) = true := by
  cases h : w[i]? <;> simp [read,h,away]

private theorem read_in (w : List Bool) (i : Nat) (hi : i < w.length) :
    moreBits (read w (i+1)) = true := by simp [read,List.getElem?_eq_getElem hi,moreBits]

private theorem read_end (w : List Bool) :
    moreBits (read w (w.length+1)) = false := by simp [read,moreBits]

private theorem selected (w : List Bool) (j : Nat) :
    bit (read w (min (j+1) (w.length+1))) = Loader.digit w j := by
  by_cases hj : j < w.length
  · rw [Nat.min_eq_left (by omega)]
    simp [read,bit,Loader.digit,hj]
  · rw [Nat.min_eq_right (by omega)]
    simp [read,bit,Loader.digit,List.getElem?_eq_none (show w.length ≤ j by omega)]

private theorem initial_one :
    put (fun _ => 0) 2 1 = store (fun _ => 0) 0 0 0 := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => simp [put,store]

private theorem write_size (j b : Nat) :
    put (store (fun _ => 0) j 0 0) 3 b = store (fun _ => 0) b 0 0 := by
  funext r
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => simp [put,store]

private theorem write_bound (j a b : Nat) :
    put (store (fun _ => 0) j a 0) 4 b = store (fun _ => 0) j b 0 := by
  funext r
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => simp [put,store]

private theorem scale_sim (hn : 6 ≤ n) (c : Nat) (cap : c*(w.length+1) < 2^K) :
    Sim w K (scale n c) (store (fun _ => 0) w.length 0 0) 0 []
      (store (fun _ => 0) w.length (c*(w.length+1)) 0) 0 := by
  induction c with
  | zero => simpa [scale] using
      (Sim.skip (w:=w) (K:=K) (n:=n) (i:=0) (v:=store (fun _ => 0) w.length 0 0))
  | succ c ih =>
    rw [Nat.succ_mul c] at cap ⊢
    apply (ih (by omega)).thenDo
    have add (a b : Nat) (op : Op) (ho : op.bound < n)
        (hv : op.valid (store (fun _ => 0) w.length a 0))
        (he : op.eval (store (fun _ => 0) w.length a 0) = b)
        (hb : b < 2^K) :
        Sim w K (assign n 4 op) (store (fun _ => 0) w.length a 0) 0 []
          (store (fun _ => 0) w.length b 0) 0 := by
      simpa only [he,write_bound] using
        (Sim.op (w:=w) (K:=K) (i:=0) (n:=n) (d:=4) (by omega) ho hv (by omega))
    apply (add _ (c*(w.length+1)+w.length) (.add 4 3)
      (by simp [Op.bound]; omega) trivial rfl (by omega)).thenDo
    exact add _ _ (.add 4 2) (by simp [Op.bound]; omega) trivial (Nat.add_assoc _ _ _) cap

private theorem home_sim (hi : i ≤ w.length+1) : Sim w K (home n) v i [] v 0 := by
  induction i with
  | zero => exact Sim.inputDone (f:=away) rfl
  | succ i ih =>
    exact Sim.inputMore (away_pos w i) (Sim.move .left (by simp [Dir.move]; omega))
      (ih (by omega))

private theorem count_sim (hn : 6 ≤ n) (j rem : Nat) (eq : j+rem = w.length)
    (space : w.length < 2^K) :
    Sim w K (count n) (store (fun _ => 0) j 0 0) (j+1) []
      (store (fun _ => 0) w.length 0 0) (w.length+1) := by
  induction rem generalizing j with
  | zero =>
    rw [Nat.add_zero] at eq
    subst j
    exact Sim.inputDone (read_end w)
  | succ rem ih =>
    have inc : Sim w K (assign n 3 (.add 3 2)) (store (fun _ => 0) j 0 0) (j+1) []
        (store (fun _ => 0) (j+1) 0 0) (j+1) := by
      simpa only [Op.eval,write_size] using
        (Sim.op (w:=w) (K:=K) (i:=j+1) (o:=.add 3 2) (v:=store (fun _ => 0) j 0 0)
          (n:=n) (d:=3) (by omega) (by simp [Op.bound]; omega) trivial
          (by change j+1 < 2^K; omega))
    exact Sim.inputMore (read_in w j (by omega))
      (inc.thenDo (Sim.move .right (by simp [Dir.move]; omega))) (ih (j+1) (by omega))

theorem init_sim (n c K : Nat) (w : List Bool) (hn : 6 ≤ n)
    (cap : 2*((c+1)*(w.length+1))+1 < 2^K) :
    Sim w K (init n c) (fun _ => 0) 0 []
      (store (fun _ => 0) w.length ((c+1)*(w.length+1)) 0) 0 := by
  have start : Sim w K (assign n 2 .one) (fun _ => 0) 0 [] (store (fun _ => 0) 0 0 0) 0 := by
    simpa only [Op.eval,initial_one] using
      (Sim.op (w:=w) (K:=K) (i:=0) (n:=n) (d:=2) (o:=.one) (v:=fun _ => 0)
        (by omega) (by simp [Op.bound]; omega) trivial (by change 1 < 2^K; omega))
  have h : w.length < 2^K := by rw [Nat.succ_mul c] at cap; omega
  exact start.thenDo ((Sim.move .right (by simp [Dir.move])).thenDo
    ((count_sim hn 0 w.length (by omega) h).thenDo
      ((home_sim (Nat.le_refl _)).thenDo (scale_sim hn (c+1) (by omega)))))

/-- Count to the requested index even when the input head is already
clamped at the right marker. No fresh work register is allocated by a pass. -/
private theorem seek_sim (hx : x+6 < n) (space : 1 < 2^K) (fits : v x < 2^K)
    (j rem : Nat) (eq : j+rem = v x) :
    Sim w K (seek n x) (store v w.length B j) (min (j+1) (w.length+1)) []
      (store v w.length B (v x)) (min (v x+1) (w.length+1)) := by
  induction rem generalizing j with
  | zero =>
    rw [Nat.add_zero] at eq
    subst j
    exact Sim.done (by omega) hx rfl (by simp [store])
  | succ rem ih =>
    have inc : Sim w K (assign n 5 (.add 5 2)) (store v w.length B j)
        (min (j+1) (w.length+1)) [] (store v w.length B (j+1)) (min (j+1) (w.length+1)) := by
      simpa only [Op.eval,put_tmp] using
        (Sim.op (w:=w) (K:=K) (i:=min (j+1) (w.length+1)) (o:=.add 5 2)
          (v:=store v w.length B j) (n:=n) (d:=5) (by omega) (by simp [Op.bound]; omega)
          trivial (by change j+1 < 2^K; omega))
    exact Sim.more (by omega) hx space rfl (by simp [store]; omega)
      (inc.thenDo (Sim.move .right (by simp only [Dir.move]; omega))) (ih (j+1) (by omega))

private theorem read_sim (hd : d+6 < n) (space : 1 < 2^K) (j : Nat) :
    Sim w K (inputTest bit (assign n (d+6) .one) (assign n (d+6) .zero))
      (store v w.length B 0) (min (j+1) (w.length+1)) []
      (store (put v d (Loader.digit w j).toNat) w.length B 0) (min (j+1) (w.length+1)) := by
  cases h : Loader.digit w j with
  | false =>
    apply Sim.inputNo ((selected w j).trans h)
    simpa only [Op.eval,put_reg] using
      (Sim.op (w:=w) (K:=K) (i:=min (j+1) (w.length+1)) (o:=.zero) (v:=store v w.length B 0)
        hd (by simp [Op.bound]; omega) trivial (Nat.two_pow_pos _))
  | true =>
    apply Sim.inputYes ((selected w j).trans h)
    simpa only [Op.eval,put_reg] using
      (Sim.op (w:=w) (K:=K) (i:=min (j+1) (w.length+1)) (o:=.one) (v:=store v w.length B 0)
        hd (by simp [Op.bound]; omega) trivial space)

/-- Read one bit with a fresh scan. The source and destination may be the
same register. Both the comparison and index scratch slots are restored. -/
theorem lookup_sim (hd : d+6 < n) (hx : x+6 < n) (hb : ∀ i, v i ≤ B)
    (cap : 2*B+1 < 2^K) :
    Sim w K (lookup n d x) (store v w.length B 0) 0 []
      (store (put v d (Loader.digit w (v x)).toNat) w.length B 0) 0 := by
  let i := min (v x+1) (w.length+1)
  have space : 1 < 2^K := by omega
  have clear : Sim w K (assign n 5 .zero) (store v w.length B (v x)) i []
      (store v w.length B 0) i := by
    simpa only [Op.eval,put_tmp] using
      (Sim.op (w:=w) (K:=K) (i:=i) (o:=.zero) (v:=store v w.length B (v x))
        (n:=n) (d:=5) (by omega) (by simp [Op.bound]; omega) trivial (Nat.two_pow_pos _))
  have walk := seek_sim (w:=w) (B:=B) (v:=v) hx space (by have := hb x; omega)
    0 (v x) (Nat.zero_add _)
  exact (Sim.move .right rfl).thenDo (walk.thenDo
    (clear.thenDo ((read_sim hd space (v x)).thenDo (home_sim (Nat.min_le_right _ _)))))

end Detector.TM
