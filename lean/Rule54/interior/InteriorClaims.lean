import Jump

/-! Certificates for the cells inside a collision. Upstream's witnesses
give the two ends of a collision. Here every row in between is covered by
overlapping blocks, and a fixed list of cells is excluded from each block. -/
namespace Interior
open Rule54 Rule54.HashLife Replay

/-- Ten cells of the terminal for one with parameter 18, in the first
128 cells of the halting word. -/
def probes : List (Nat × Bool) :=
  [(0,true),(4,false),(21,true),(108,false),(109,true),(112,true),(115,false),
   (119,true),(122,true),(123,false)]

def Core (r : Row) (p : Int) : Prop := ∀ e ∈ probes, r (p+(e.1:Int)) = e.2

/-- The cells of r on [lo,hi) determine a shrinking interval of every later
row. No translate of the probes fits in one of these intervals during the
first n steps. -/
def Free (r : Row) (lo hi : Int) (n : Nat) : Prop :=
  ∀ s < n, ∀ p : Int, lo+s ≤ p → p+128 ≤ hi-s → ¬Core (steps s r) p

theorem Free.agree {a b : Row} {lo hi : Int} {n : Nat} (h : ∀ i, lo ≤ i → i < hi → a i = b i)
    (f : Free b lo hi n) : Free a lo hi n := by
  have same (s : Nat) : ∀ i, lo+s ≤ i → i < hi-s → steps s a i = steps s b i := by
    induction s with
    | zero => intro i l u; exact h i (by omega) (by omega)
    | succ s ih =>
      intro i l u
      change cell _ _ _ = cell _ _ _
      rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
  intro s hs p l u c
  refine f s hs p l u fun e he => ?_
  have small : ∀ e ∈ probes, e.1 < 128 := by decide
  have := small e he
  rw [← same s _ (by omega) (by omega)]
  exact c e he

theorem Free.later {r : Row} {lo hi : Int} {m n : Nat}
    (a : Free r lo hi m) (b : Free (steps m r) (lo+m) (hi-m) n) : Free r lo hi (m+n) := by
  intro s hs p l u
  by_cases h : s < m
  · exact a s h p l u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [steps_add]
  exact b j (by omega) p (by omega) (by omega)

/-- Two overlapping intervals cover their union if the overlap is long
enough to contain every translate that leaves the first of them. -/
theorem Free.join {r : Row} {a b c d : Int} {n : Nat} (wide : c+2*n+125 ≤ b)
    (x : Free r a b n) (y : Free r c d n) : Free r a d n := by
  intro s hs p l u
  by_cases e : p+128 ≤ b-s
  · exact x s hs p l e
  · exact y s hs p (by omega) u

/-- Pairs and triples of adjacent blocks. -/
def P (k : Nat) (a b : Tree) : Prop := ∀ (x : BRow) (i : Int),
  window x i (k+1) = read (k+1) a → window x (i+span (k+1)) (k+1) = read (k+1) b →
  Free (ungroup x) (4*i) (4*(i+2*span (k+1))) (4*HashLife.ticks k)

def T (k : Nat) (a b c : Tree) : Prop := ∀ (x : BRow) (i : Int),
  window x i (k+1) = read (k+1) a → window x (i+span (k+1)) (k+1) = read (k+1) b →
  window x (i+2*span (k+1)) (k+1) = read (k+1) c →
  Free (ungroup x) (4*i) (4*(i+3*span (k+1))) (4*HashLife.ticks k)

theorem evolve_ticks (n : Nat) (x : BRow) : evolve H n x = Rule54.ticks n x := by
  induction n with
  | zero => rfl
  | succ n ih => change HashLife.step H (evolve H n x) = tick (Rule54.ticks n x); rw [ih]; rfl

private theorem halves {x : BRow} {i : Int} {k : Nat} {a b : Tree}
    (h : window x i (k+2) = read (k+2) (.fork a b)) :
    window x i (k+1) = read (k+1) a ∧ window x (i+span (k+1)) (k+1) = read (k+1) b :=
  Prod.mk.inj h

private theorem advance {x : BRow} {i : Int} {k : Nat} {a b c : Tree} (j : J k a b c)
    (l : window x i (k+1) = read (k+1) a) (r : window x (i+span (k+1)) (k+1) = read (k+1) b) :
    window (Rule54.ticks (HashLife.ticks k) x) (i+span k) (k+1) = read (k+1) c := by
  have h := jump_window H k x i
  rw [show window x i (k+2) = (read (k+1) a, read (k+1) b) from Prod.ext l r, evolve_ticks] at h
  exact h.symm.trans j

/-- Four blocks, in two halves of time. -/
theorem pair (k : Nat) (big : 31 ≤ HashLife.ticks k + HashLife.ticks k) (a b c d x y z : Tree)
    (p : J k a b x) (q : J k b c y) (r : J k c d z)
    (u : T k a b c) (v : T k b c d) (w : T k x y z) : P (k+1) (.fork a b) (.fork c d) := by
  intro X i l h
  obtain ⟨ha,hb⟩ := halves l
  obtain ⟨hc,hd⟩ := halves h
  have sk := span_ticks k
  have s1 : span (k+1) = span k + span k := rfl
  have s2 : span (k+2) = span (k+1) + span (k+1) := rfl
  have s3 : span (k+1+1) = span (k+1) + span (k+1) := rfl
  have t1 : HashLife.ticks (k+1) = HashLife.ticks k + HashLife.ticks k := rfl
  rw [s2] at hc hd ⊢
  have hc' : window X (i+2*span (k+1)) (k+1) = read (k+1) c := by rw [← hc]; congr 1; omega
  have hd' : window X (i+span (k+1)+2*span (k+1)) (k+1) = read (k+1) d := by
    rw [← hd]; congr 1; omega
  have hc2 : window X (i+span (k+1)+span (k+1)) (k+1) = read (k+1) c := by
    rw [← hc]; congr 1; omega
  have early := Free.join (by omega) (u X i ha hb hc')
    (v X (i+span (k+1)) hb hc2 hd')
  have hx := advance p ha hb
  have hy := advance q hb hc2
  have hz := advance r (i:=i+2*span (k+1)) hc' (by rw [← hd']; congr 1; omega)
  have late := w _ (i+span k) hx (by rw [← hy]; congr 1; omega) (by rw [← hz]; congr 1; omega)
  rw [t1, Nat.mul_add]
  have e := steps_ungroup (HashLife.ticks k) X
  have both := Free.later (m:=4*HashLife.ticks k) early (by
    rw [e]
    have lo : 4*(i+span k) = 4*i+((4*HashLife.ticks k : Nat):Int) := by omega
    have hi : 4*(i+span k+3*span (k+1)) =
        4*(i+span (k+1)+3*span (k+1)) - ((4*HashLife.ticks k : Nat):Int) := by omega
    rwa [lo,hi] at late)
  rwa [show i+2*(span (k+1)+span (k+1)) = i+span (k+1)+3*span (k+1) by omega]

/-- Three blocks. Near the end of the time interval the seam between the
two pairs is covered by the three blocks reached at half time. -/
theorem seam (k : Nat) (big : 31 ≤ HashLife.ticks k + HashLife.ticks k)
    (a b c d e f x y z : Tree)
    (p : J k b c x) (q : J k c d y) (r : J k d e z)
    (u : P (k+1) (.fork a b) (.fork c d)) (v : P (k+1) (.fork c d) (.fork e f))
    (w : T k x y z) : T (k+1) (.fork a b) (.fork c d) (.fork e f) := by
  intro X i ha hb hc
  have sk := span_ticks k
  have s1 : span (k+1) = span k + span k := rfl
  have s2 : span (k+2) = span (k+1) + span (k+1) := rfl
  have s3 : span (k+1+1) = span (k+1) + span (k+1) := rfl
  have t1 : HashLife.ticks (k+1) = HashLife.ticks k + HashLife.ticks k := rfl
  obtain ⟨_,b2⟩ := halves ha
  obtain ⟨c1,d1⟩ := halves hb
  obtain ⟨e1,_⟩ := halves hc
  have left := u X i ha hb
  have right := v X (i+span (k+2)) hb (by rw [← hc]; congr 1; omega)
  have hx := advance p b2 (by rw [← c1]; congr 1; omega)
  have hy := advance q c1 d1
  have hz := advance r d1 (by rw [← e1]; congr 1; omega)
  have late := w _ (i+span (k+1)+span k) hx (by rw [← hy]; congr 1; omega)
    (by rw [← hz]; congr 1; omega)
  rw [← steps_ungroup] at late
  intro s hs pos l h
  by_cases A : pos+128 ≤ 4*(i+2*span (k+2)) - s
  · exact left s hs pos l A
  by_cases B : 4*(i+span (k+2)) + s ≤ pos
  · exact right s hs pos B (by omega)
  have lt : 4*HashLife.ticks k ≤ s := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lt
  rw [steps_add]
  exact late j (by omega) pos (by omega) (by omega)

/-! The smallest blocks are evaluated. The first cell is the most
significant bit, and a step drops one bit at each end. -/

def flat : Nat → Tree → Nat :=
  Nat.rec (motive:=fun _ => Tree → Nat)
    (fun t => match t with
      | .leaf a => Nat.mod a 16
      | .fork _ _ => 0)
    (fun k f t => match t with
      | .fork a b => Nat.add (Nat.shiftLeft (f a) (Nat.mul 4 (Nat.shiftLeft 1 k))) (f b)
      | _ => Nat.add (Nat.shiftLeft (f t) (Nat.mul 4 (Nat.shiftLeft 1 k))) (f t))

def next (n : Nat) : Nat := Nat.xor (Nat.shiftRight n 1) (Nat.lor n (Nat.shiftRight n 2))

/-- Bit j is one if the probes that ask for a one find it at translate j. -/
def ones (n m : Nat) : Nat :=
  Nat.land m (Nat.land (Nat.land (Nat.shiftRight n 127) (Nat.shiftRight n 106))
    (Nat.land (Nat.land (Nat.shiftRight n 18) (Nat.shiftRight n 15))
      (Nat.land (Nat.shiftRight n 8) (Nat.shiftRight n 5))))

/-- Bit j is one if a probe that asks for a zero finds a one. -/
def faults (n : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.shiftRight n 123) (Nat.shiftRight n 19))
    (Nat.lor (Nat.shiftRight n 12) (Nat.shiftRight n 4))

def misses (n m : Nat) : Bool := Nat.beq (Nat.land (ones n m) (faults n)) (ones n m)

def sweep : Nat → Nat → Nat → Bool :=
  Nat.rec (motive:=fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ f n m => and (misses n m) (f (next n) (Nat.shiftRight m 2)))

/-- The bits of n are the cells of r on [lo,lo+len), in reverse order. -/
def Codes (n len : Nat) (r : Row) (lo : Int) : Prop :=
  ∀ j < len, n.testBit j = r (lo+len-1-j)

theorem Codes.next {n len : Nat} {r : Row} {lo : Int} (h : Codes n (len+2) r lo) :
    Codes (next n) len (step r) (lo+1) := by
  intro j hj
  change ((n >>> 1) ^^^ (n ||| (n >>> 2))).testBit j = cell _ _ _
  rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    h (1+j) (by omega),h j (by omega),h (2+j) (by omega),cell,Bool.or_comm,
    show lo+((len+2 : Nat):Int)-1-((1+j : Nat):Int) = lo+1+len-1-j by omega,
    show lo+((len+2 : Nat):Int)-1-((2+j : Nat):Int) = lo+1+len-1-j-1 by omega,
    show lo+((len+2 : Nat):Int)-1-((j : Nat):Int) = lo+1+len-1-j+1 by omega]

theorem misses_sound {n c : Nat} {r : Row} {lo : Int} (h : Codes n (c+127) r lo)
    (ok : misses n (2^c-1) = true) (p : Int) (l : lo ≤ p) (u : p+128 ≤ lo+(c+127:Nat)) :
    ¬Core r p := by
  intro core
  have all := Nat.eq_of_beq_eq_true ok
  let j := (lo+(c+127:Nat)-128-p).toNat
  have hj : j < c := by dsimp [j]; omega
  have at' (o : Nat) (ho : o ≤ 127) : n.testBit (127-o+j) = r (p+o) := by
    rw [h _ (by omega)]; congr 1; dsimp [j]; omega
  have val (o : Nat) (b : Bool) (m : (o,b) ∈ probes) (ho : o ≤ 127) :
      n.testBit (127-o+j) = b := (at' o ho).trans (core _ m)
  have yes : (ones n (2^c-1)).testBit j = true := by
    change ((2^c-1) &&& (((n >>> 127) &&& (n >>> 106)) &&& (((n >>> 18) &&& (n >>> 15)) &&&
      ((n >>> 8) &&& (n >>> 5))))).testBit j = true
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
      val 0 true (by decide) (by decide),val 21 true (by decide) (by decide),
      val 109 true (by decide) (by decide),val 112 true (by decide) (by decide),
      val 119 true (by decide) (by decide),val 122 true (by decide) (by decide),hj]
    rfl
  have no : (faults n).testBit j = false := by
    change (((n >>> 123) ||| (n >>> 19)) ||| ((n >>> 12) ||| (n >>> 4))).testBit j = false
    simp only [Nat.testBit_or,Nat.testBit_shiftRight,
      val 4 false (by decide) (by decide),val 108 false (by decide) (by decide),
      val 115 false (by decide) (by decide),val 123 false (by decide) (by decide)]
    rfl
  have e := congrArg (Nat.testBit · j) all
  change (ones n (2^c-1) &&& faults n).testBit j = _ at e
  rw [Nat.testBit_and,yes,no] at e
  simp only [yes] at e
  exact Bool.noConfusion e

theorem sweep_sound (t : Nat) : ∀ (c n : Nat) (r : Row) (lo : Int), 2*t ≤ c+1 →
    Codes n (c+127) r lo → sweep t n (2^c-1) = true →
    Free r lo (lo+(c+127:Nat)) t := by
  induction t with
  | zero => intro c n r lo _ _ _ s hs; omega
  | succ t ih =>
    intro c n r lo big code ok s hs p l u
    have both : misses n (2^c-1) = true ∧
        sweep t (next n) (Nat.shiftRight (2^c-1) 2) = true := by
      have := ok
      change (misses n (2^c-1) && sweep t (next n) (Nat.shiftRight (2^c-1) 2)) = true at this
      simpa using this
    cases s with
    | zero => exact misses_sound code both.1 p (by omega) (by omega)
    | succ s =>
      have hc : ∃ d, c = d+2 := ⟨c-2,by omega⟩
      obtain ⟨d,rfl⟩ := hc
      have mask : Nat.shiftRight (2^(d+2)-1) 2 = 2^d-1 := by
        change (2^(d+2)-1) >>> 2 = _
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
        congr 1; exact propext ⟨fun h => by omega,fun h => by omega⟩
      have rest := ih d (next n) (step r) (lo+1) (by omega)
        (Codes.next (by rwa [show d+127+2 = d+2+127 by omega])) (by rw [← mask]; exact both.2)
      have := rest s (by omega) p (by omega) (by omega)
      have e : steps (s+1) r = steps s (step r) := by
        rw [Nat.add_comm,steps_add]; rfl
      rwa [e]

theorem flat_codes (k : Nat) (t : Tree) : flat k t < 2^(4*HashLife.ticks k) ∧
    ∀ (x : BRow) (i : Int), window x i k = read k t →
      Codes (flat k t) (4*HashLife.ticks k) (ungroup x) (4*i) := by
  induction k generalizing t with
  | zero =>
    have digit (n : Nat) (v : Nibble) (e : v.toNat = n) : n < 2^4 ∧
        ∀ (x : BRow) (i : Int), x i = v → Codes n 4 (ungroup x) (4*i) := by
      subst e
      refine ⟨v.isLt,fun x i h j hj => ?_⟩
      change v.getLsbD j = (x ((4*i+4-1-j)/4)).getLsbD (3-((4*i+4-1-j)%4).toNat)
      rw [show (4*i+4-1-(j:Int))/4=i by omega,h]
      congr 1; omega
    cases t with
    | leaf a => exact digit (a%16) (BitVec.ofNat 4 a) (BitVec.toNat_ofNat ..)
    | fork a b => exact digit 0 0 rfl
  | succ k ih =>
    have shape : Nat.mul 4 (Nat.shiftLeft 1 k) = 4*HashLife.ticks k := by
      change 4 * (1 <<< k) = _
      rw [Nat.shiftLeft_eq,Nat.one_mul,ticks_pow]
    have two (a b : Tree) (v : Nat)
        (hv : v = Nat.add (Nat.shiftLeft (flat k a) (Nat.mul 4 (Nat.shiftLeft 1 k))) (flat k b)) :
        v < 2^(4*HashLife.ticks (k+1)) ∧
        ∀ (x : BRow) (i : Int), window x i (k+1) = (read k a,read k b) →
          Codes v (4*HashLife.ticks (k+1)) (ungroup x) (4*i) := by
      obtain ⟨la,ca⟩ := ih a
      obtain ⟨lb,cb⟩ := ih b
      have len : 4*HashLife.ticks (k+1) = 4*HashLife.ticks k + 4*HashLife.ticks k := by
        rw [HashLife.ticks]; omega
      have val : v = 2^(4*HashLife.ticks k) * flat k a + flat k b := by
        rw [hv,shape]
        change flat k a <<< _ + _ = _
        rw [Nat.shiftLeft_eq,Nat.mul_comm]
      constructor
      · rw [val,len,Nat.pow_add]
        have := Nat.mul_le_mul_left (2^(4*HashLife.ticks k)) (Nat.succ_le_of_lt la)
        rw [Nat.mul_succ] at this
        omega
      intro x i h j hj
      obtain ⟨ha,hb⟩ := Prod.mk.inj h
      have sp := span_ticks k
      rw [val]
      by_cases low : j < 4*HashLife.ticks k
      · rw [Nat.testBit_two_pow_mul_add _ lb,if_pos low,cb x _ hb j low]
        congr 1; omega
      · rw [Nat.testBit_two_pow_mul_add _ lb,if_neg low,ca x _ ha _ (by omega)]
        congr 1; omega
    cases t with
    | leaf a => exact two (.leaf a) (.leaf a) _ rfl
    | fork a b => exact two a b _ rfl

def leafCheck (a b c : Tree) : Bool :=
  sweep 64 (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (flat 5 a) 128) (flat 5 b)) 128)
    (flat 5 c)) 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem leaf (a b c : Tree) (ok : leafCheck a b c = true) : T 4 a b c := by
  intro x i ha hb hc
  obtain ⟨_,ca⟩ := flat_codes 5 a
  obtain ⟨lb,cb⟩ := flat_codes 5 b
  obtain ⟨lc,cc⟩ := flat_codes 5 c
  have t5 : HashLife.ticks 5 = 32 := rfl
  have s5 : span (4+1) = 32 := rfl
  rw [t5] at lb lc
  have ca := ca x _ ha
  have cb := cb x _ hb
  have cc := cc x _ hc
  have code : Codes (((flat 5 a <<< 128) + flat 5 b) <<< 128 + flat 5 c) (257+127)
      (ungroup x) (4*i) := by
    intro j hj
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.mul_comm _ (2^128),Nat.mul_comm (flat 5 a),
      Nat.testBit_two_pow_mul_add _ lc]
    split
    · rename_i h
      rw [cc j h]; congr 1; omega
    rename_i h
    rw [Nat.testBit_two_pow_mul_add _ lb]
    split
    · rename_i h'
      rw [cb _ h']; congr 1; omega
    · rw [ca _ (by omega)]; congr 1; omega
  have f := sweep_sound 64 257 _ _ _ (by decide) code (by
    exact ok)
  rwa [show 4*i+((257+127 : Nat):Int) = 4*(i+3*span (4+1)) by omega] at f

theorem bigEnough (j : Nat) : 31 ≤ HashLife.ticks (j+4) + HashLife.ticks (j+4) := by
  rw [ticks_pow,Nat.pow_add]
  have := Nat.pow_pos (n:=j) (show 0 < 2 by decide)
  omega

end Interior
