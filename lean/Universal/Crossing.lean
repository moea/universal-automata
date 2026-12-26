/-
The street automaton with only the four planar kinds simulates the one with crossings: each tile becomes 9 x 9 tiles, each step 17 steps.
The blocks were found by a SAT solver; here Lean runs all of them, in the four street directions, for all inputs.
-/
import Universal.Radius
namespace CA

/-- the number with binary digits f 0, .., f (n - 1) -/
def digits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => digits f n + (if f n then 2 ^ n else 0)

theorem digits_lt (f : Nat → Bool) (n : Nat) : digits f n < 2 ^ n := by
  induction n with
  | zero => simp [digits]
  | succ n ih => simp only [digits, Nat.pow_succ]; split <;> omega

theorem testBit_digits (f : Nat → Bool) : ∀ n i, i < n → (digits f n).testBit i = f i := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    have hl := digits_lt f n
    simp only [digits]
    by_cases e : i = n
    · subst e
      cases hf : f i with
      | false => simpa using Nat.testBit_lt_two_pow hl
      | true => simp only [ite_true]; rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hl]; rfl
    · split
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt (by omega)]; exact ih i (by omega)
      · exact ih i (by omega)

def planarOf : Nat → Planar
  | 0 => .bounce
  | 1 => .mainOn
  | 2 => .otherOn
  | _ => .gate

/-- For a kind and the parities of its column and row: the kinds of the 81 tiles (two binary digits each, row by row), and the tiles that show h and v at rest. -/
def cell9 : Full → Bool → Bool → Nat × Nat × Nat
  | .cross, false, false => (0x34200fbec2a00efac689c3f76d24bf8ca7ce08bb0, 0x5f30fbb0ee020b8283e, 0xad7cfb7d3e11098bc54)
  | .cross, false, true => (0x84efabbb475a8bee33fcce89023c34c2eec007a0, 0x1e05600fd9c4ff79fe02, 0xa0d06aad8cae7deac01)
  | .cross, true, false => (0x2b400eee0c70f2018accff32ef8a9747bbabec48, 0x80ff3dfe4737e00d40f0, 0x1006af7cea636aac160a0)
  | .cross, true, true => (0x3b882cf68cbf861e77f0d8a4ebec02a0efbc0207, 0xf8283a080ee1bbe19f40, 0x547a32110f97dbe7d6a0)
  | .forkA, false, false => (0x10218e04b2cebef12e439bd430627c3fec8b09990, 0x7a71bb0082381b87800, 0x891d9b85021f1f81000)
  | .forkA, false, true => (0xe4eda43e1f3008f9c1812680a81b7f93eef83160, 0x1e04130cc6070990fc02, 0xa0c199c8a06331cae01)
  | .forkA, true, false => (0x2530beef1bf790a80a61090dbc8033d2f069ec6c, 0x807e1321c0c6619040f0, 0x100ea7198c0a2733060a0)
  | .forkA, true, true => (0x1998388eff0f624305f9b06e13eface3842c9201, 0x3c3b0388201bb1cbc0, 0x103f1f08143b371220)
  | .forkB, false, false => (0x30200c3000e00c1000c8000eec02383048600b200, 0x45cf278fc3f0f03c0c0a, 0x8ae7ef87c7e1f8781604)
  | .forkB, false, true => (0x6c0f829c3bc200a0324c02200003000000c000c0, 0x603848787c7fdf9fea2, 0x203024303ebf3fffc51)
  | .forkB, true, false => (0xc000c00000300002200c63028020fb0da0bc0e4, 0x8aff3f7fc7c3c24380c0, 0x1147fff9faf8184818080)
  | .forkB, true, true => (0x2380248430b200eec0008c0010c02c0030c0203, 0xa060781e1f87e3c9e744, 0x40d03c3f0fc7c3efcea2)
  | .andA, false, false => (0x13888b3904a04e36fa4309dec2a6fbbc679a008b0, 0x204b38be381f8000e, 0x10997532391580414)
  | .andA, false, true => (0x6c092e3b07f63b8238b0c89ab5bb9802eec80564, 0x1004180797804511fc00, 0x80c180e07cac56aa800)
  | .andA, true, false => (0x65408eee009bb97a988c38b20bb27f43b2e180e4, 0x7f114403d3c0304010, 0x2aad46a7c0e0306020)
  | .andA, true, true => (0x388029b64fbbe6a0edd8306be72c42841b3888b1, 0xe0003f038fa39a408000, 0x504035138995d3210000)
  | .andB, false, false => (0x21a189d0b0a38c0cb64cbcd48d64bf8c33360b880, 0x70f07a70866c0780002, 0x8058d91d861b0580c04)
  | .andB, false, true => (0x40ab8c9338edbc8183fb2b9f8044492eef80540, 0x100c000486405ff1fc02, 0x818080106e3715eae01)
  | .andB, true, false => (0x540beee184440bdba3bf0908f9ecb318cba8040, 0x807f1ff404c240006010, 0x100eaf51d8ec100203020)
  | .andB, true, true => (0x8b827330cbf865c85cf8c678c0cb28381d89292, 0x80003c06cc21cbc1e1c0, 0x4060341b0c3713634020)
  | .joinA, false, false => (0x30000fa6c278fec8ca41d8decee403b28b332feb0, 0x5e301b809e2a0f80c0e, 0xac7e1b45063b9d40604)
  | .joinA, false, true => (0x28cefc20738db8f0ca23dc4ba8e33cbc32ec02560, 0x1e07180d06001dd97ee2, 0xa0d0a88070a87dfac01)
  | .joinA, true, false => (0x25600ee30f8f32cab84df228c3cb9cb3420fecca, 0x8efd377000c16031c0f0, 0x1006bf7c2a1c022a160a0)
  | .joinA, true, true => (0x3afe3338a3b006ecedc9d068c8efcb60e6bc0003, 0xe0603e0a8f203b018f40, 0x40c0573b8c145b0fc6a0)
  | .joinB, false, false => (0x300882cd36678defd66c88deece4f83ecdd0032a0, 0x40a303ab0be8a2390400, 0x807179badd6cfe7c0200)
  | .joinB, false, true => (0xcee30ee63fcec1ab42ccfc9099a3c400eef82554, 0x7c3f8780c78301f0fce0, 0x2a6802c20382e1d9ac00)
  | .joinB, true, false => (0x5560beec004f299818fcce07a90ecff26ec32ecc, 0xe7e1f0183c603c3f87c, 0x6b370e838086802ca8)
  | .joinB, true, true => (0x2a3001dcef0bc6ceedc88e65fedcb6671ce08803, 0x41388a2fa1ab818a04, 0x807cfe6d76bb3d1c02)
  | .onlyA, false, false => (0x1998233344002200050300020000000000000400, 0x3f0f8f87fef3ff7c8a, 0x1f1f07cfe77ff9bf14)
  | .onlyA, false, true => (0x100002600001420380301000380001000380064, 0x140783d0fdde7f7f9f4a0, 0xa0f01e9bcfeff3fbec50)
  | .onlyA, true, false => (0x6400b00010000b00010300b02050000260000100, 0xa5f3fdfcf77e1783c05, 0x146fbf9fefe7b2f01e0a)
  | .onlyA, true, true => (0x40000000000002000301400220004733209990, 0xa27dff9effc3e3e1f800, 0x51fb3ffdcfe7c1f1f000)
  | .onlyB, false, false => (0x120983a2c638ced75e648bec5ed2baa8f8f303ab0, 0xe23db080e8000f8c8e, 0x4371a2d16c04034704)
  | .onlyB, false, true => (0xeee138533b47a89ba2ec40ba9eb2fcd39ec80264, 0x1fc530110018004793c80, 0xaac721808048867ba840)
  | .onlyB, true, false => (0x66008edb1cfe3adab804ee2b98ab47b314b12eec, 0x2793c4003001101947f, 0x42bbcc224020309c6aa)
  | .onlyB, true, true => (0x3ab033cbcaaba1ed4ef8866d75eccb24e2b09821, 0xe263e0002e021b788e00, 0x41c580406d168b1d8400)
  | .turnA, false, false => (0x10000fa6e678fec8ce41d86ecee403b28f332deb0, 0x5e201b809c2a0f80c0e, 0xac7e1f47033b9d40604)
  | .turnA, false, true => (0x28cedc2071cdb8f0ca23dc4ba8e33cfc326e02664, 0x1e07180d06001d997efe, 0xa0d0a88070a87df8801)
  | .turnA, true, false => (0x66602e630fcf32cab84df228c3cb9cd3420decca, 0xfefd337000c16031c0f0, 0x10023f7c2a1c022a160a0)
  | .turnA, true, true => (0x3ade333ca3b006ecee49d06cc8efcb66e6bc0001, 0xe0603e0a87203b008f40, 0x40c0573b981c5f0fc6a0)
  | .turnB, false, false => (0x15898db006e7eaf9830e7e1afae4f142327f00bb3, 0x70fa063f098381908c3e, 0x9d4f319d8749242e54)
  | .turnB, false, true => (0x8ed3efd43ea9a357b5bb0b6ccbce213238b2524, 0x1e1c5c04d963f63104e0, 0xa0d3aed73f8e70b0000)
  | .turnB, true, false => (0x61638b23122cf8ce783b97b5729aaf05fef1ec80, 0xe4118df8d36407470f0, 0x1a1ce3f9d6eb960a0)
  | .turnB, true, true => (0x33b803f632053c6ebe92f6c309beaf6e4039c9895, 0xf86213038321f8c0be1c, 0x54e84925c37319e57200)

def kind9 (d : Nat × Nat × Nat) (i : Nat) : Planar := planarOf (d.1 >>> (2 * i) % 4)

/-- is column x (row y) of the block an even one in the plane? ox: the block's own column is odd -/
def evenAt (o : Bool) (x : Nat) : Bool := (x % 2 == 0) != o

/-- One step inside the block. The street in the middle gets a (row) and b (column) from outside, all other streets nothing. -/
def in9h (oy : Bool) (a : Bool) (h : Nat) (x y : Nat) : Bool :=
  if evenAt oy y then (if x = 0 then y == 4 && a else h.testBit (9 * y + (x - 1))) else (if x = 8 then y == 4 && a else h.testBit (9 * y + (x + 1)))
def in9v (ox : Bool) (b : Bool) (v : Nat) (x y : Nat) : Bool :=
  if evenAt ox x then (if y = 0 then x == 4 && b else v.testBit (9 * (y - 1) + x)) else (if y = 8 then x == 4 && b else v.testBit (9 * (y + 1) + x))

def out9 (d : Nat × Nat × Nat) (ox oy a b : Bool) (s : Nat × Nat) (i : Nat) : Tile Planar :=
  tileOut Planar.out (evenAt ox (i % 9) == evenAt oy (i / 9)) (kind9 d i) (in9h oy a s.1 (i % 9) (i / 9)) (in9v ox b s.2 (i % 9) (i / 9))

def step9 (d : Nat × Nat × Nat) (ox oy a b : Bool) (s : Nat × Nat) : Nat × Nat :=
  (digits (fun i => (out9 d ox oy a b s i).h) 81, digits (fun i => (out9 d ox oy a b s i).v) 81)

/-- the inputs arrive in the first step only -/
def run9 (d : Nat × Nat × Nat) (ox oy a b : Bool) : Nat → Nat × Nat
  | 0 => d.2
  | t + 1 => step9 d ox oy (t == 0 && a) (t == 0 && b) (run9 d ox oy a b t)

/-- where the outputs leave -/
def exitX (oy : Bool) : Nat := if oy then 0 else 8
def exitY (ox : Bool) : Nat := if ox then 0 else 8

/-- nothing leaves the block -/
def quiet9 (ox oy : Bool) (s : Nat × Nat) : Bool :=
  (List.range 9).all fun y => !s.1.testBit (9 * y + (if evenAt oy y then 8 else 0)) && !s.2.testBit (9 * (if evenAt ox y then 8 else 0) + y)

/-- n more steps from state s, all quiet, ending in state z -/
def ends9 (d : Nat × Nat × Nat) (ox oy : Bool) (z : Nat × Nat) : Nat → Nat × Nat → Bool
  | 0, s => s.1 == z.1 && s.2 == z.2
  | n + 1, s => quiet9 ox oy s && ends9 d ox oy z n (step9 d ox oy false false s)

/-- the rest picture with output bits p, q -/
def show9 (d : Nat × Nat × Nat) (ox oy p q : Bool) : Nat × Nat :=
  (d.2.1 ||| (if p then 2 ^ (9 * 4 + exitX oy) else 0), d.2.2 ||| (if q then 2 ^ (9 * exitY ox + 4) else 0))

def works9 (k : Full) (ox oy a b : Bool) : Bool :=
  let d := cell9 k ox oy
  let r := tileOut Full.out (ox == oy) k a b
  quiet9 ox oy d.2 && ends9 d ox oy (show9 d ox oy r.h r.v) 16 (step9 d ox oy a b d.2)

set_option Elab.async false
set_option maxRecDepth 100000
theorem works_cross : ∀ ox oy a b, works9 .cross ox oy a b = true := by decide +kernel
theorem works_forkA : ∀ ox oy a b, works9 .forkA ox oy a b = true := by decide +kernel
theorem works_forkB : ∀ ox oy a b, works9 .forkB ox oy a b = true := by decide +kernel
theorem works_andA : ∀ ox oy a b, works9 .andA ox oy a b = true := by decide +kernel
theorem works_andB : ∀ ox oy a b, works9 .andB ox oy a b = true := by decide +kernel
theorem works_joinA : ∀ ox oy a b, works9 .joinA ox oy a b = true := by decide +kernel
theorem works_joinB : ∀ ox oy a b, works9 .joinB ox oy a b = true := by decide +kernel
theorem works_onlyA : ∀ ox oy a b, works9 .onlyA ox oy a b = true := by decide +kernel
theorem works_onlyB : ∀ ox oy a b, works9 .onlyB ox oy a b = true := by decide +kernel
theorem works_turnA : ∀ ox oy a b, works9 .turnA ox oy a b = true := by decide +kernel
theorem works_turnB : ∀ ox oy a b, works9 .turnB ox oy a b = true := by decide +kernel

theorem works_all (k : Full) (ox oy a b : Bool) : works9 k ox oy a b = true := by
  cases k
  · exact works_cross ox oy a b
  · exact works_forkA ox oy a b
  · exact works_forkB ox oy a b
  · exact works_andA ox oy a b
  · exact works_andB ox oy a b
  · exact works_joinA ox oy a b
  · exact works_joinB ox oy a b
  · exact works_onlyA ox oy a b
  · exact works_onlyB ox oy a b
  · exact works_turnA ox oy a b
  · exact works_turnB ox oy a b

/-! ### Side by side -/

theorem ends9_sound (d : Nat × Nat × Nat) (ox oy a b : Bool) (z : Nat × Nat) : ∀ n t, 1 ≤ t → ends9 d ox oy z n (run9 d ox oy a b t) = true →
    (∀ k, t ≤ k → k < t + n → quiet9 ox oy (run9 d ox oy a b k) = true) ∧ run9 d ox oy a b (t + n) = z := by
  intro n
  induction n with
  | zero =>
    intro t _ h
    simp only [ends9, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨fun k h1 h2 => by omega, Prod.ext h.1 h.2⟩
  | succ n ih =>
    intro t ht h
    simp only [ends9, Bool.and_eq_true] at h
    have e : step9 d ox oy false false (run9 d ox oy a b t) = run9 d ox oy a b (t + 1) := by
      simp only [run9, show (t == 0) = false by simp; omega, Bool.false_and]
    rw [e] at h
    obtain ⟨g1, g2⟩ := ih (t + 1) (by omega) h.2
    refine ⟨fun k h1 h2 => ?_, by rw [← g2]; congr 1; omega⟩
    by_cases hk : k = t
    · subst hk; exact h.1
    · exact g1 k (by omega) (by omega)

theorem run9_ok (k : Full) (ox oy a b : Bool) :
    (∀ t, t < 17 → quiet9 ox oy (run9 (cell9 k ox oy) ox oy a b t) = true) ∧
    run9 (cell9 k ox oy) ox oy a b 17 = show9 (cell9 k ox oy) ox oy (tileOut Full.out (ox == oy) k a b).h (tileOut Full.out (ox == oy) k a b).v := by
  have w := works_all k ox oy a b
  simp only [works9, Bool.and_eq_true] at w
  have e : step9 (cell9 k ox oy) ox oy a b (cell9 k ox oy).2 = run9 (cell9 k ox oy) ox oy a b 1 := by simp [run9]
  rw [e] at w
  obtain ⟨g1, g2⟩ := ends9_sound _ ox oy a b _ 16 1 (by omega) w.2
  refine ⟨fun t ht => ?_, g2⟩
  cases t with
  | zero => exact w.1
  | succ t => exact g1 (t + 1) (by omega) (by omega)

theorem quiet9_h {ox oy : Bool} {s : Nat × Nat} (h : quiet9 ox oy s = true) (y : Nat) (hy : y < 9) : s.1.testBit (9 * y + (if evenAt oy y then 8 else 0)) = false := by
  simp only [quiet9, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact (h y hy).1
theorem quiet9_v {ox oy : Bool} {s : Nat × Nat} (h : quiet9 ox oy s = true) (x : Nat) (hx : x < 9) : s.2.testBit (9 * (if evenAt ox x then 8 else 0) + x) = false := by
  simp only [quiet9, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact (h x hx).2

section
variable (c : Config (Tile Full))

/-- what tile (x, y) reads -/
def rowIn (x y : Int) : Bool := if y % 2 = 0 then (c (x - 1) y).h else (c (x + 1) y).h
def colIn (x y : Int) : Bool := if x % 2 = 0 then (c x (y - 1)).v else (c x (y + 1)).v

def oddB (x : Int) : Bool := x % 2 == 1

/-- block (X, Y) at time t, tile (lx, ly) -/
def block9 (X Y : Int) (t : Nat) (lx ly : Nat) : Tile Planar :=
  let d := cell9 (c X Y).kind (oddB X) (oddB Y)
  let s := run9 d (oddB X) (oddB Y) (rowIn c X Y) (colIn c X Y) t
  ⟨kind9 d (9 * ly + lx), s.1.testBit (9 * ly + lx) || (t == 0 && 9 * ly + lx == 9 * 4 + exitX (oddB Y) && (c X Y).h),
    s.2.testBit (9 * ly + lx) || (t == 0 && 9 * ly + lx == 9 * exitY (oddB X) + 4 && (c X Y).v)⟩

def plane9 (t : Nat) : Config (Tile Planar) := fun x y => block9 c (x / 9) (y / 9) t (x % 9).toNat (y % 9).toNat

theorem even9 (y : Int) : evenAt (oddB (y / 9)) (y % 9).toNat = (y % 2 == 0) := by
  have h : ((y % 9).toNat % 2 = 0) ↔ ((y % 9) % 2 = 0) := by omega
  rcases (show (y / 9) % 2 = 0 ∨ (y / 9) % 2 = 1 by omega) with a | a <;> rcases (show (y % 9) % 2 = 0 ∨ (y % 9) % 2 = 1 by omega) with b | b
  · rw [show (y % 2 == 0) = true by simp; omega]; simp [evenAt, oddB, a, h.2 b]
  · rw [show (y % 2 == 0) = false by simp; omega]; simp [evenAt, oddB, a, show (y % 9).toNat % 2 = 1 by omega]
  · rw [show (y % 2 == 0) = false by simp; omega]; simp [evenAt, oddB, a, h.2 b]
  · rw [show (y % 2 == 0) = true by simp; omega]; simp [evenAt, oddB, a, show (y % 9).toNat % 2 = 1 by omega]

theorem in_row (t : Nat) (ht : t < 17) (x y : Int) :
    (if y % 2 = 0 then (plane9 c t (x - 1) y).h else (plane9 c t (x + 1) y).h) =
    in9h (oddB (y / 9)) (t == 0 && rowIn c (x / 9) (y / 9)) (run9 (cell9 (c (x / 9) (y / 9)).kind (oddB (x / 9)) (oddB (y / 9))) (oddB (x / 9)) (oddB (y / 9)) (rowIn c (x / 9) (y / 9)) (colIn c (x / 9) (y / 9)) t).1 (x % 9).toNat (y % 9).toNat := by
  have ev := even9 y
  have hy : (y % 9).toNat < 9 := by omega
  have hx : (x % 9).toNat < 9 := by omega
  by_cases e : y % 2 = 0
  · have ev : evenAt (oddB (y / 9)) (y % 9).toNat = true := by rw [ev]; simpa using e
    rw [ite_eq_left e]; simp only [in9h, ev, ite_true]
    rcases split_pred x 9 (by omega) with ⟨k, a, b⟩ | ⟨k, a, b⟩
    · rw [ite_eq_right (by omega)]
      simp only [plane9, block9, a, b, show (x % 9 - 1).toNat = (x % 9).toNat - 1 by omega]
      have : (9 * (y % 9).toNat + ((x % 9).toNat - 1) == 9 * 4 + exitX (oddB (y / 9))) = false := by
        cases o : oddB (y / 9) with
        | false => simp only [exitX, beq_eq_false_iff_ne]; simp; omega
        | true => rw [o] at ev; simp only [evenAt] at ev; simp at ev; simp only [exitX, beq_eq_false_iff_ne]; simp; omega
      rw [this]; simp
    · rw [ite_eq_left (by omega)]
      simp only [plane9, block9, a, b, show ((9 : Int) - 1).toNat = 8 by rfl]
      have q := quiet9_h ((run9_ok (c (x / 9 - 1) (y / 9)).kind (oddB (x / 9 - 1)) (oddB (y / 9)) (rowIn c (x / 9 - 1) (y / 9)) (colIn c (x / 9 - 1) (y / 9))).1 t ht) _ hy
      rw [ev] at q; simp only [ite_true] at q
      rw [q, Bool.false_or]
      cases o : oddB (y / 9) with
      | false =>
        have : (9 * (y % 9).toNat + 8 == 9 * 4 + exitX false) = ((y % 9).toNat == 4) := by simp only [exitX]; rw [Bool.eq_iff_iff]; simp; omega
        rw [this, show rowIn c (x / 9) (y / 9) = (c (x / 9 - 1) (y / 9)).h by simp only [rowIn]; rw [ite_eq_left (by simp [oddB] at o; omega)]]
        cases (t == 0) <;> cases ((y % 9).toNat == 4) <;> simp
      | true =>
        rw [o] at ev; simp only [evenAt] at ev; simp at ev
        have h1 : (9 * (y % 9).toNat + 8 == 9 * 4 + exitX true) = false := by simp only [exitX, beq_eq_false_iff_ne]; simp; omega
        have h2 : ((y % 9).toNat == 4) = false := by simp; omega
        rw [h1, h2]; simp
  · have ev : evenAt (oddB (y / 9)) (y % 9).toNat = false := by rw [ev]; simpa using e
    rw [ite_eq_right e]; simp only [in9h, ev, Bool.false_eq_true, ite_false]
    rcases split_succ x 9 (by omega) with ⟨k, a, b⟩ | ⟨k, a, b⟩
    · rw [ite_eq_right (by omega)]
      simp only [plane9, block9, a, b, show (x % 9 + 1).toNat = (x % 9).toNat + 1 by omega]
      have : (9 * (y % 9).toNat + ((x % 9).toNat + 1) == 9 * 4 + exitX (oddB (y / 9))) = false := by
        cases o : oddB (y / 9) with
        | false => rw [o] at ev; simp only [evenAt] at ev; simp at ev; simp only [exitX, beq_eq_false_iff_ne]; simp; omega
        | true => simp only [exitX, beq_eq_false_iff_ne]; simp; omega
      rw [this]; simp
    · rw [ite_eq_left (by omega)]
      simp only [plane9, block9, a, b, show (0 : Int).toNat = 0 by rfl]
      have q := quiet9_h ((run9_ok (c (x / 9 + 1) (y / 9)).kind (oddB (x / 9 + 1)) (oddB (y / 9)) (rowIn c (x / 9 + 1) (y / 9)) (colIn c (x / 9 + 1) (y / 9))).1 t ht) _ hy
      rw [ev] at q; simp only [Bool.false_eq_true, ite_false] at q
      rw [q, Bool.false_or]
      cases o : oddB (y / 9) with
      | true =>
        have : (9 * (y % 9).toNat + 0 == 9 * 4 + exitX true) = ((y % 9).toNat == 4) := by simp only [exitX]; rw [Bool.eq_iff_iff]; simp; omega
        rw [this, show rowIn c (x / 9) (y / 9) = (c (x / 9 + 1) (y / 9)).h by simp only [rowIn]; rw [ite_eq_right (by simp [oddB] at o; omega)]]
        cases (t == 0) <;> cases ((y % 9).toNat == 4) <;> simp
      | false =>
        rw [o] at ev; simp only [evenAt] at ev; simp at ev
        have h1 : (9 * (y % 9).toNat + 0 == 9 * 4 + exitX false) = false := by simp only [exitX, beq_eq_false_iff_ne]; simp; omega
        have h2 : ((y % 9).toNat == 4) = false := by simp; omega
        rw [h1, h2]; simp

theorem in_col (t : Nat) (ht : t < 17) (x y : Int) :
    (if x % 2 = 0 then (plane9 c t x (y - 1)).v else (plane9 c t x (y + 1)).v) =
    in9v (oddB (x / 9)) (t == 0 && colIn c (x / 9) (y / 9)) (run9 (cell9 (c (x / 9) (y / 9)).kind (oddB (x / 9)) (oddB (y / 9))) (oddB (x / 9)) (oddB (y / 9)) (rowIn c (x / 9) (y / 9)) (colIn c (x / 9) (y / 9)) t).2 (x % 9).toNat (y % 9).toNat := by
  have ev := even9 x
  have hy : (y % 9).toNat < 9 := by omega
  have hx : (x % 9).toNat < 9 := by omega
  by_cases e : x % 2 = 0
  · have ev : evenAt (oddB (x / 9)) (x % 9).toNat = true := by rw [ev]; simpa using e
    rw [ite_eq_left e]; simp only [in9v, ev, ite_true]
    rcases split_pred y 9 (by omega) with ⟨k, a, b⟩ | ⟨k, a, b⟩
    · rw [ite_eq_right (by omega)]
      simp only [plane9, block9, a, b, show (y % 9 - 1).toNat = (y % 9).toNat - 1 by omega]
      have : (9 * ((y % 9).toNat - 1) + (x % 9).toNat == 9 * exitY (oddB (x / 9)) + 4) = false := by
        cases o : oddB (x / 9) with
        | false => simp only [exitY, beq_eq_false_iff_ne]; simp; omega
        | true => rw [o] at ev; simp only [evenAt] at ev; simp at ev; simp only [exitY, beq_eq_false_iff_ne]; simp; omega
      rw [this]; simp
    · rw [ite_eq_left (by omega)]
      simp only [plane9, block9, a, b, show ((9 : Int) - 1).toNat = 8 by rfl]
      have q := quiet9_v ((run9_ok (c (x / 9) (y / 9 - 1)).kind (oddB (x / 9)) (oddB (y / 9 - 1)) (rowIn c (x / 9) (y / 9 - 1)) (colIn c (x / 9) (y / 9 - 1))).1 t ht) _ hx
      rw [ev] at q; simp only [ite_true] at q
      rw [q, Bool.false_or]
      cases o : oddB (x / 9) with
      | false =>
        have : (9 * 8 + (x % 9).toNat == 9 * exitY false + 4) = ((x % 9).toNat == 4) := by simp only [exitY]; rw [Bool.eq_iff_iff]; simp; omega
        rw [this, show colIn c (x / 9) (y / 9) = (c (x / 9) (y / 9 - 1)).v by simp only [colIn]; rw [ite_eq_left (by simp [oddB] at o; omega)]]
        cases (t == 0) <;> cases ((x % 9).toNat == 4) <;> simp
      | true =>
        rw [o] at ev; simp only [evenAt] at ev; simp at ev
        have h1 : (9 * 8 + (x % 9).toNat == 9 * exitY true + 4) = false := by simp only [exitY, beq_eq_false_iff_ne]; simp; omega
        have h2 : ((x % 9).toNat == 4) = false := by simp; omega
        rw [h1, h2]; simp
  · have ev : evenAt (oddB (x / 9)) (x % 9).toNat = false := by rw [ev]; simpa using e
    rw [ite_eq_right e]; simp only [in9v, ev, Bool.false_eq_true, ite_false]
    rcases split_succ y 9 (by omega) with ⟨k, a, b⟩ | ⟨k, a, b⟩
    · rw [ite_eq_right (by omega)]
      simp only [plane9, block9, a, b, show (y % 9 + 1).toNat = (y % 9).toNat + 1 by omega]
      have : (9 * ((y % 9).toNat + 1) + (x % 9).toNat == 9 * exitY (oddB (x / 9)) + 4) = false := by
        cases o : oddB (x / 9) with
        | false => rw [o] at ev; simp only [evenAt] at ev; simp at ev; simp only [exitY, beq_eq_false_iff_ne]; simp; omega
        | true => simp only [exitY, beq_eq_false_iff_ne]; simp; omega
      rw [this]; simp
    · rw [ite_eq_left (by omega)]
      simp only [plane9, block9, a, b, show (0 : Int).toNat = 0 by rfl]
      have q := quiet9_v ((run9_ok (c (x / 9) (y / 9 + 1)).kind (oddB (x / 9)) (oddB (y / 9 + 1)) (rowIn c (x / 9) (y / 9 + 1)) (colIn c (x / 9) (y / 9 + 1))).1 t ht) _ hx
      rw [ev] at q; simp only [Bool.false_eq_true, ite_false] at q
      rw [q, Bool.false_or]
      cases o : oddB (x / 9) with
      | true =>
        have : (9 * 0 + (x % 9).toNat == 9 * exitY true + 4) = ((x % 9).toNat == 4) := by simp only [exitY]; rw [Bool.eq_iff_iff]; simp
        rw [this, show colIn c (x / 9) (y / 9) = (c (x / 9) (y / 9 + 1)).v by simp only [colIn]; rw [ite_eq_right (by simp [oddB] at o; omega)]]
        cases (t == 0) <;> cases ((x % 9).toNat == 4) <;> simp
      | false =>
        rw [o] at ev; simp only [evenAt] at ev; simp at ev
        have h1 : (9 * 0 + (x % 9).toNat == 9 * exitY false + 4) = false := by simp only [exitY, beq_eq_false_iff_ne]; simp; omega
        have h2 : ((x % 9).toNat == 4) = false := by simp; omega
        rw [h1, h2]; simp

theorem plane9_step (t : Nat) (ht : t < 17) : streetStep Planar.out (plane9 c t) = plane9 c (t + 1) := by
  funext x y
  have hy : (y % 9).toNat < 9 := by omega
  have hx : (x % 9).toNat < 9 := by omega
  have e1 : (9 * (y % 9).toNat + (x % 9).toNat) % 9 = (x % 9).toNat := by omega
  have e2 : (9 * (y % 9).toNat + (x % 9).toNat) / 9 = (y % 9).toNat := by omega
  have par : ((x + y) % 2 == 0) = (evenAt (oddB (x / 9)) (x % 9).toNat == evenAt (oddB (y / 9)) (y % 9).toNat) := by
    rw [even9, even9]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with a | a <;> rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with b | b <;> simp [a, b] <;> omega
  show tileOut Planar.out _ (plane9 c t x y).kind _ _ = _
  rw [in_row c t ht, in_col c t ht, par]
  simp only [plane9, block9, run9, step9]
  rw [testBit_digits _ 81 _ (by omega), testBit_digits _ 81 _ (by omega)]
  simp only [out9, e1, e2, show (t + 1 == 0) = false by rfl, Bool.false_and, Bool.or_false]
  cases (evenAt (oddB (x / 9)) (x % 9).toNat == evenAt (oddB (y / 9)) (y % 9).toNat) <;> rfl

theorem plane9_end : plane9 c 17 = plane9 (streetStep Full.out c) 0 := by
  funext x y
  have hy : (y % 9).toNat < 9 := by omega
  have hx : (x % 9).toNat < 9 := by omega
  have par : (oddB (x / 9) == oddB (y / 9)) = ((x / 9 + y / 9) % 2 == 0) := by
    simp only [oddB]
    rcases (show (x / 9) % 2 = 0 ∨ (x / 9) % 2 = 1 by omega) with a | a <;> rcases (show (y / 9) % 2 = 0 ∨ (y / 9) % 2 = 1 by omega) with b | b <;> simp [a, b] <;> omega
  have r := (run9_ok (c (x / 9) (y / 9)).kind (oddB (x / 9)) (oddB (y / 9)) (rowIn c (x / 9) (y / 9)) (colIn c (x / 9) (y / 9))).2
  rw [par] at r
  have s : tileOut Full.out ((x / 9 + y / 9) % 2 == 0) (c (x / 9) (y / 9)).kind (rowIn c (x / 9) (y / 9)) (colIn c (x / 9) (y / 9)) = streetStep Full.out c (x / 9) (y / 9) := rfl
  have kd : (streetStep Full.out c (x / 9) (y / 9)).kind = (c (x / 9) (y / 9)).kind := by
    rw [← s]; simp only [tileOut]; split <;> rfl
  have tb : ∀ (m n i : Nat) (p : Bool), (m ||| (if p then 2 ^ n else 0)).testBit i = (m.testBit i || (i == n && p)) := by
    intro m n i p
    cases p with
    | false => simp
    | true => simp only [ite_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_true]; congr 1; rw [Bool.eq_iff_iff]; simp; exact eq_comm
  simp only [plane9, block9, r, s, show9, tb, kd]
  simp [run9]

theorem plane9_run : ∀ (k t : Nat), t + k ≤ 17 → iter (Street Planar.out).step k (quads (plane9 c t)) = quads (plane9 c (t + k)) := by
  intro k
  induction k with
  | zero => intro t _; rfl
  | succ k ih =>
    intro t h
    simp only [iter]
    rw [quads_step, plane9_step c t (by omega), ih (t + 1) (by omega)]
    congr 2; omega
end

/-- the start picture of a tile -/
def pat9 (ox oy : Bool) (q : Tile Full) (lx ly : Nat) : Tile Planar :=
  let d := cell9 q.kind ox oy
  ⟨kind9 d (9 * ly + lx), d.2.1.testBit (9 * ly + lx) || (9 * ly + lx == 9 * 4 + exitX oy && q.h), d.2.2.testBit (9 * ly + lx) || (9 * ly + lx == 9 * exitY ox + 4 && q.v)⟩

theorem plane9_zero (c : Config (Tile Full)) (x y : Int) : plane9 c 0 x y = pat9 (oddB (x / 9)) (oddB (y / 9)) (c (x / 9) (y / 9)) (x % 9).toNat (y % 9).toNat := by
  simp [plane9, block9, run9, pat9]

/-- different kinds have different blocks, and at rest nothing shows at the exits -/
theorem kinds_differ : ∀ (ox oy : Bool) (k k' : Full), (∀ y < 9, ∀ x < 9, kind9 (cell9 k ox oy) (9 * y + x) = kind9 (cell9 k' ox oy) (9 * y + x)) → k = k' := by
  intro ox oy k k'
  cases ox <;> cases oy <;> cases k <;> cases k' <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide +kernel))
theorem exits_free : ∀ (ox oy : Bool) (k : Full), (cell9 k ox oy).2.1.testBit (9 * 4 + exitX oy) = false ∧ (cell9 k ox oy).2.2.testBit (9 * exitY ox + 4) = false := by
  intro ox oy k; cases ox <;> cases oy <;> cases k <;> decide +kernel

theorem pat9_inj (ox oy : Bool) (p q : Tile Full) (h : ∀ x y : Nat, x < 9 → y < 9 → pat9 ox oy p x y = pat9 ox oy q x y) : p = q := by
  have k : p.kind = q.kind := kinds_differ ox oy _ _ fun y hy x hx => congrArg Tile.kind (h x y hx hy)
  have a := congrArg Tile.h (h (exitX oy) 4 (by cases oy <;> decide) (by omega))
  have b := congrArg Tile.v (h 4 (exitY ox) (by omega) (by cases ox <;> decide))
  simp only [pat9, exits_free, beq_self_eq_true, Bool.true_and, Bool.false_or] at a b
  cases p; cases q; simp only at k a b; subst k a b; rfl

/-- **Four planar kinds are enough.** -/
theorem planar_simulates_full : Simulates (Street Planar.out) (Street Full.out) := by
  let φ : Quad Full → Int → Int → Quad Planar := fun q i j a b =>
    let x := 2 * i + (if a then 1 else 0)
    let y := 2 * j + (if b then 1 else 0)
    pat9 (oddB (x / 9)) (oddB (y / 9)) (q (oddB (x / 9)) (oddB (y / 9))) (x % 9).toNat (y % 9).toNat
  have key : ∀ d : Config (Tile Full), quads (plane9 d 0) = enc 9 φ (quads d) := by
    intro d; funext x y a b
    have A : (0 : Int) ≤ (if a then 1 else 0) ∧ (if a then (1 : Int) else 0) < 2 := by cases a <;> simp
    have B : (0 : Int) ≤ (if b then 1 else 0) ∧ (if b then (1 : Int) else 0) < 2 := by cases b <;> simp
    simp only [quads, plane9_zero, enc, φ]
    generalize (if a then (1 : Int) else 0) = a' at *
    generalize (if b then (1 : Int) else 0) = b' at *
    have o : ∀ (x a' : Int), 0 ≤ a' → a' < 2 → oddB ((2 * x + a') / 9) = oddB ((2 * (x % 9) + a') / 9) ∧ (2 * x + a') % 9 = (2 * (x % 9) + a') % 9 ∧
        (2 * x + a') / 9 = 2 * (x / 9) + (if oddB ((2 * (x % 9) + a') / 9) then 1 else 0) := by
      intro x a' h0 h1
      have e : (2 * x + a') / 9 = 2 * (x / 9) + (2 * (x % 9) + a') / 9 := by omega
      have l : (2 * (x % 9) + a') / 9 = 0 ∨ (2 * (x % 9) + a') / 9 = 1 := by omega
      refine ⟨?_, by omega, ?_⟩
      · simp only [oddB]; congr 1; omega
      · rw [e]; rcases l with l | l <;> rw [l] <;> rfl
    obtain ⟨x1, x2, x3⟩ := o x a' A.1 A.2
    obtain ⟨y1, y2, y3⟩ := o y b' B.1 B.2
    rw [x1, y1, x2, y2, x3, y3]
  refine ⟨9, 17, φ, by omega, by omega, ?_, ?_⟩
  · intro s t h
    funext ox oy
    apply pat9_inj ox oy
    intro x y hx hy
    let X : Int := (if ox then 9 else 0) + x
    let Y : Int := (if oy then 9 else 0) + y
    have hX : X / 9 = (if ox then 1 else 0) ∧ X % 9 = x ∧ 0 ≤ X ∧ X < 18 := by simp only [X]; cases ox <;> simp <;> omega
    have hY : Y / 9 = (if oy then 1 else 0) ∧ Y % 9 = y ∧ 0 ≤ Y ∧ Y < 18 := by simp only [Y]; cases oy <;> simp <;> omega
    have e := congrFun (congrFun (h (X / 2) (Y / 2) (by omega) (by omega) (by omega) (by omega)) (oddB X)) (oddB Y)
    have rX : 2 * (X / 2) + (if oddB X then 1 else 0) = X := by
      rcases (show X % 2 = 0 ∨ X % 2 = 1 by omega) with a | a <;> simp [oddB, a] <;> omega
    have rY : 2 * (Y / 2) + (if oddB Y then 1 else 0) = Y := by
      rcases (show Y % 2 = 0 ∨ Y % 2 = 1 by omega) with a | a <;> simp [oddB, a] <;> omega
    have oX : oddB (X / 9) = ox := by rw [hX.1]; cases ox <;> rfl
    have oY : oddB (Y / 9) = oy := by rw [hY.1]; cases oy <;> rfl
    simp only [φ, rX, rY, oX, oY, hX.2.1, hY.2.1, Int.toNat_natCast] at e
    exact e
  · intro q
    -- every plane of squares is a plane of tiles
    let d : Config (Tile Full) := fun x y => q (x / 2) (y / 2) (oddB x) (oddB y)
    have hd : quads d = q := by
      funext x y a b
      simp only [quads, d]
      have r : ∀ (x : Int) (a : Bool), (2 * x + (if a then 1 else 0)) / 2 = x ∧ oddB (2 * x + (if a then 1 else 0)) = a := by
        intro x a; cases a <;> simp [oddB] <;> omega
      rw [(r x a).1, (r y b).1, (r x a).2, (r y b).2]
    have run := plane9_run d 17 0 (by omega)
    rw [Nat.zero_add, plane9_end, key, key, hd, ← quads_step, hd] at run
    exact run

/-- **U is intrinsically universal**: the street automaton with its four planar kinds. -/
theorem planar_universal : IntrinsicallyUniversal (Street Planar.out) := street_universal.of_simulates planar_simulates_full

#print axioms planar_universal
end CA
