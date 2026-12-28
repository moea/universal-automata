import Universal.BlinkTiles

namespace CA.R252Tiles.Fast

def step (w s : Nat) : Nat :=
  let u := s <<< w
  let d := s >>> w
  let l := s <<< 1
  let e := s >>> 1
  s ^^^ ((u &&& d) ||| (l &&& e) ||| ((u ||| d) &&& (l ||| e)))

def next (b : Shape) (q : Seams) (t s : Nat) : Nat :=
  (step b.w s &&& b.inner) ||| b.frame q (t + 1)

def check (b : Shape) (q : Seams) (final : Nat) : Nat → Nat → Nat → Bool
  | 0, t, s => b.seamsOk q t s && (s &&& b.inner == final)
  | n + 1, t, s => b.seamsOk q t s && check b q final n (t + 1) (next b q t s)

theorem step_eq (w full s k : Nat) (hk : full.testBit k = true) :
    (step w s).testBit k = ((Rule.ofNat 252).packedStep w full s).testBit k := by
  simp only [step, Rule.packedStep, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_pick, hk]
  generalize (s <<< w).testBit k = u
  generalize (s >>> w).testBit k = d
  generalize (s <<< 1).testBit k = l
  generalize (s >>> 1).testBit k = e
  generalize s.testBit k = c
  revert u d l e c
  decide

theorem next_eq {b : Shape} (h : b.inner &&& b.full = b.inner) (q : Seams) (t s : Nat) :
    next b q t s = b.next (Rule.ofNat 252) q t s := by
  unfold next Shape.next
  congr 1
  apply Nat.eq_of_testBit_eq
  intro k
  have hk := congrArg (fun u : Nat => u.testBit k) h
  simp only [Nat.testBit_and] at hk ⊢
  cases hi : b.inner.testBit k with
  | false => simp
  | true =>
    simp only [hi, Bool.true_and] at hk
    rw [step_eq _ _ _ _ hk]

theorem check_eq {b : Shape} (h : b.inner &&& b.full = b.inner) (q : Seams)
    (final n t s : Nat) :
    check b q final n t s = b.check (Rule.ofNat 252) q final n t s := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih => rw [check, Shape.check, next_eq h, ih]

def run (T : TileSet) (F : BlinkTiles.Film) (k : Planar) (ox oy h v a b : Bool) : Bool :=
  let q := BlinkTiles.seams F ox oy ⟨k,h,v⟩ a b
  (T.box.inner &&& T.box.full == T.box.inner) &&
    check T.box q (T.pic ox oy (tileOut Planar.out (ox == oy) k a b)) T.G 0
      (T.pic ox oy ⟨k,h,v⟩ &&& T.box.inner ||| T.box.frame q 0)

theorem run_sound (T : TileSet) (F : BlinkTiles.Film) (k : Planar) (ox oy h v a b : Bool)
    (e : run T F k ox oy h v a b = true) :
    BlinkTiles.run T F (Rule.ofNat 252) k ox oy h v a b = true := by
  simp only [run, Bool.and_eq_true, beq_iff_eq] at e
  rw [BlinkTiles.run, ← check_eq e.1]
  exact e.2

#print axioms run_sound
end CA.R252Tiles.Fast

namespace CA.R252Tiles.Fast

/-- A checkpoint contains both the interior and the current frame. -/
def segment (b : Shape) (q : Seams) (src dst len t : Nat) : Bool :=
  match len with
  | 0 => src == dst
  | n+1 => b.seamsOk q t src && segment b q (next b q t src) dst n (t+1)

theorem concat (b : Shape) (q : Seams) (src mid dst n m t : Nat)
    (h : segment b q src mid n t = true)
    (g : segment b q mid dst m (t+n) = true) :
    segment b q src dst (n+m) t = true := by
  induction n generalizing src t with
  | zero =>
    simp only [segment, beq_iff_eq] at h
    simpa [h] using g
  | succ n ih =>
    rw [Nat.succ_add, segment]
    rw [segment, Bool.and_eq_true] at h
    rw [Bool.and_eq_true]
    refine ⟨h.1, ih _ _ h.2 ?_⟩
    rw [show t+1+n = t+n.succ by omega]
    exact g

theorem finish (b : Shape) (q : Seams) (src mid final n m t : Nat)
    (h : segment b q src mid n t = true)
    (g : check b q final m (t+n) mid = true) :
    check b q final (n+m) t src = true := by
  induction n generalizing src t with
  | zero =>
    simp only [segment, beq_iff_eq] at h
    simpa [h] using g
  | succ n ih =>
    rw [Nat.succ_add, check]
    rw [segment, Bool.and_eq_true] at h
    rw [Bool.and_eq_true]
    refine ⟨h.1, ih _ _ h.2 ?_⟩
    rw [show t+1+n = t+n.succ by omega]
    exact g

def same (q r : Seams) (t : Nat) : Bool :=
  q.left t == r.left t && q.right t == r.right t &&
  q.up t == r.up t && q.down t == r.down t

def agree (q r : Seams) : Nat → Nat → Bool
  | 0, t => same q r t
  | n+1, t => same q r t && agree q r n (t+1)

theorem check_congr (b : Shape) (q r : Seams) (final n t s : Nat)
    (h : agree q r n t = true) :
    check b q final n t s = check b r final n t s := by
  have same0 : ∀ k u, agree q r k u = true → same q r u = true := by
    intro k u e
    cases k <;> simp only [agree, Bool.and_eq_true] at e
    · exact e
    · exact e.1
  have ok : ∀ k u x, agree q r k u = true → b.seamsOk q u x = b.seamsOk r u x := by
    intro k u x e
    have a := same0 k u e
    simp only [same, Bool.and_eq_true, beq_iff_eq] at a
    simp only [Shape.seamsOk, a.1.1.1, a.1.1.2, a.1.2, a.2]
  induction n generalizing t s with
  | zero => rw [check, check, ok _ _ _ h]
  | succ n ih =>
    rw [check, check, ok _ _ _ h]
    rw [agree, Bool.and_eq_true] at h
    rw [ih _ _ h.2]
    have a := same0 _ _ h.2
    simp only [same, Bool.and_eq_true, beq_iff_eq] at a
    simp only [next, Shape.frame, a.1.1.1, a.1.1.2, a.1.2, a.2]

#print axioms finish
#print axioms check_congr
end CA.R252Tiles.Fast
