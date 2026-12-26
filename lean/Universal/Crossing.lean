/-
The street automaton U, with its two kinds "pass" and "gate", simulates the one with crossings (the eleven kinds of Macro.lean):
each tile becomes 13 x 13 tiles, each step 21 steps.
In U the output that leaves a tile in the direction of its main input can only come from a gate, and a gate sends its result both ways.
So a block shows such an output with both bits of its exit tile; the second bit is read inside the block in the first step of the next round.
A run therefore starts from the picture the block shows, not from the block at rest, and all sixteen combinations of shown bits and inputs are checked.
The blocks were found by a SAT solver; here Lean runs all of them, in the four street directions.
For the runs the whole block is two numbers and a step a few operations on them (fast13); fast13_eq says that this is the step tile by tile.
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
  | 0 => .pass
  | _ => .gate

/-- For a kind and the parities of its column and row: the kinds of the 169 tiles (one binary digit each, row by row; 1 is a gate), and the tiles that show h and v at rest. -/
def cell13 : Full → Bool → Bool → Nat × Nat × Nat
  | .cross, false, false => (0x1fbe367e35da22d9782e56cfadb82fdaef55fffff9f, 0x103023882013e02000082f00260ac1ff8000000, 0x103021882415606101082d41760bd1558000000)
  | .cross, false, true => (0x1fe3fd5fb77117e57ed5a959633eefc10fd5faaffde, 0xc5010060618100100107860001958ffc000, 0x85090868e08b021081868622a1958aac000)
  | .cross, true, false => (0x1f7feabf57fc57fff95d2c7bac73efe1defdfa7f8ff, 0x7fe35700000cc014003094013c4000810000000, 0x6aa35702880cc036003084812c4020810000000)
  | .cross, true, true => (0x1f3fffff55edcff73a27ed543e1b5ca22ee23698fbf, 0x3ff0b88b8000e2fe0260a0e0022c21e38000, 0x3551988b045062d41670a0c5062c31618000)
  | .forkA, false, false => (0x5163ed9b78f1a4ae0b8558eb001762001558000000, 0xcf01e83880860b00f8880001e2003ff8000000, 0xcd056830c1c60f105888444162011558004000)
  | .forkA, false, true => (0x84b9d9bf6f2accab53c9aab5d16976ab5b07caeacb, 0x6787fc000000000000001601f01001fc000, 0x6682ac000000000002801600b01080ac000)
  | .forkA, true, false => (0xf406aa77b000074000031000000400000100000040, 0x7ff34f000030000000000000000000000000000, 0x6aa34b0a0830008000000000000000000000000)
  | .forkA, true, true => (0x77bf2b55a3dcfdbbfa6b349e3dff9dfb55bcffd9d, 0x3ff0188c0820223a0b8080c0063fe1860000, 0x4003551188c0c606332199080c4063541860000)
  | .forkB, false, false => (0x1fbffedfe6f3cff5fcbb5ffffa7fffffbff7ffbffbf, 0x30f18e83001f8000002002001803001e0000000, 0x30d186871015800400200300180340160000000)
  | .forkB, false, true => (0x10f73dd7b7cab55ffd65acd94c17af414555faae2aa, 0x1e61ff000600100100006060001558ffc000, 0x1a60ab800600300108086062aa1558aac000)
  | .forkB, true, false => (0x1ebbcfbcddfac7d7f95cafbb5ffff7ebdf5ffb7feff, 0x41e00d1f80d3400404704603307003000000000, 0x41a20d1aa8d3428604306603306003000000000)
  | .forkB, true, true => (0x1f3fffff6fefbfd7fa6fbbf6f87def8f7f5ffafffbf, 0x3cc0620e2020020c0000f2c09e3801800000, 0x34c1660c2061020c1050d2c4963001800000)
  | .andA, false, false => (0x1dbff6b865cce25d7c16575fadbb1feaef55fffff9f, 0x10b02f880090200208f88f00062ac1ff8000000, 0x10b025880410204300588d44462ad1558000000)
  | .andA, false, true => (0x1fc3fc0fb3f0afd9bdf5ba69743db7dabff87aaffdb, 0x1e1801c41c0041f4070041609f10c0ffc000, 0x21a1880c41820c1a40f2841628b1088aac000)
  | .andA, true, false => (0x1b7feabc3bfaa7db79312cbadd77d7ea1f9be07fa7f, 0x7fe00f1ff0d1401005f040030470030f0000000, 0x6aa20b1aa8d1429a04b0608b0460230b0800000)
  | .andA, true, true => (0x1f3fffff55edcff93affe8b4b47b5c8792c336fffb7, 0x3ff0b88b000662800000bf00182e39e18000, 0x3551988b445662901400b5051c2c71618000)
  | .andB, false, false => (0x1fbff67ab5d8e2db7cbe572ff73ad7e96e55fffff9f, 0x103023882011e00000083400020820ff8000000, 0x103021882411604100083441020c30558000000)
  | .andB, false, true => (0x1fe7fdbff6f50fdd9d2bbee908bdfbee3f2e7aaffdb, 0x220504190012158000019a3c51050b6c000, 0x220f84190002148022019a2c11040a2c000)
  | .andB, true, false => (0x1f7beabd6bf5efb378252efba97af7695fdfe07fa7f, 0x6da0451078b7000003509004b00140080000000, 0x68a0c11868b3808802508000b003e0080000000)
  | .andB, true, true => (0x1f3fffff55e94fb53a3ffed4a81b7482a2ea36dbfb7, 0x3ff0808bf82262c20280a120022c81e10000, 0x3551c08f547262d016c0a105022c81610000)
  | .joinA, false, false => (0x1fffb559bfc03a387082585729b803f8ef57fffff9f, 0x3ff3a6800818e000000000000030c1fe0000000, 0x3551a6850c186041000000041030c1560000000)
  | .joinA, false, true => (0x1fcdfc0fb6fab7d21fabbfb52aff41f8bf9f7a37fda, 0x1e78ff400001f19e07fc60031f0000004000, 0x81a68ab400a00b19a8aac60230b0008004000)
  | .joinA, true, false => (0x1ffffebd8ff317777cc571eb5bfcdfd91edffa7faff, 0x7e103010000444000005e05d05d03cc0000000, 0x6a32301080846420a005a06f05b82cc0000000)
  | .joinA, true, true => (0x1fbfffff7de2afdbbbabebd4e07bacd577d5bd7fff7, 0x35d0208ba00220220200a2e3fe0920120000, 0x35d03089a04321201350a2c1560900120000)
  | .joinB, false, false => (0x1fbffe7ff5ff23ff77fe7fffffbfebff6fcdfffff9f, 0x300383a019e00000080080023021878000000, 0x30018324196001000800c0063031858000000)
  | .joinB, false, true => (0x1fabfc1ffafd59843cd7ab69d43e5bfcbf987daffdf, 0x19f8c50040014014004005e01f1dc0cfc000, 0x2019a8cd026803c01c00e007a02b1988cac000)
  | .joinB, true, false => (0x1f7f6abcfbf9ffdf787f3feb37febfffffffff7ffff, 0x7fe1cf1c00d000000c001603f00000000000000, 0x6aa2cb1a00d002800c001602b00000000000000)
  | .joinB, true, true => (0x1f3ffffdc7edffd33923f55c269d489d7f55baff7bf, 0xf800003ff02e8e0807e3fe1a60000, 0x1000d004003551278c1c4563541a60000)
  | .onlyA, false, false => (0x1755b55b9fe2ea7afcea5bee96b35a756955f6e625a, 0x3ff1bd8020e0200208088202222423ff8000000, 0x35519d84346021030818c246062431558000000)
  | .onlyA, false, true => (0x2c80441f3ceac010000004000001002001dc0ac042, 0x6183fc000000000000000000001981fc000, 0x8206182ac002000000000000000201980ac000)
  | .onlyA, true, false => (0xf40eaa79b000044000011000004400007100000040, 0x7ff30f000040000010000004000003000000000, 0x6aa30b080840020010008004002003000800000)
  | .onlyA, true, true => (0x17942a935c2ae080008075548008000003003800400, 0x3f00a8080008038008008000003801800000, 0x4003501a80d404803001800c004003001800000)
  | .onlyB, false, false => (0x161ef6de15ebe005a6be6a7fb6936064f959f7e621a, 0x3cf03f8b000022800008bc81e02033fb8000000, 0x34d1558b045022811408b4c5642131598000000)
  | .onlyB, false, true => (0x190ee7e5baf026f6b5ffb5da1b1747750cd5faae7ae, 0x1e0000067e13510500706463000558ffc000, 0x1a0088066a335187083864e3aa0558aac000)
  | .onlyB, true, false => (0x1fbffabeb7fb1fff79df3beb83f6ef60febbff7ffff, 0x1fe1f31e00d401400f000003c000600f0000000, 0x1aa0b31a80d403600b000802c002600b0000000)
  | .onlyB, true, true => (0x1f3ffffb55e8eeb57a6bae6eaeda37adbed4f6dffbf, 0x3ff0868be02e02c00a80a3c27a2f81e78000, 0x3551c68f407603d01e80f7475a3d11658000)
  | .turnA, false, false => (0x1d5df4dfb1a8f23b7cf259cfe7724f3ee955f6e621a, 0x3e91a20008392000000001820e38e2db0000000, 0x3491a00500392000040001061e38f0510000000)
  | .turnA, false, true => (0x1ffffdfff3ffafeb1f4baeb5cffffdffffff7ffdfbf, 0x1801c01001f07e01cc1800c1001000c000, 0x1800c01208b06a82cc1820c1001800c000)
  | .turnA, true, false => (0x900eaa71f0010054004017800005000001c0000040, 0x7ff30d001001400400300000000000000000000, 0x6aa30d083801c00e00300080000000000000000)
  | .turnA, true, true => (0x17800a03543be000008035578000000000000000000, 0x3fe1a6000008038018000000000000000000, 0x4003541a6051048030018004000000000000000)
  | .turnB, false, false => (0x618b6c156008000002001540000000000000000000, 0x3ce3fe000000000000000000000000000000000, 0x34c156001000000000000000000000000000000)
  | .turnB, false, true => (0x186be5b57ef6b6e0b5fdbaaa5a176b6abd287aae3ca, 0x6783f4000000000000017e1ff1000ffc000, 0x8006682b4000000000020016a0ab1008aac000)
  | .turnB, true, false => (0x194eeaa76c605dfd70edb37d6b9cee7a97adf6ea25a, 0x7ff33c0000c10070170171cc3c1fc0fd0000000, 0x6aa32c0820c102601b01e18e2c1aa0ad0000000)
  | .turnB, true, true => (0x125dcfcb55f5a1d6ef5b75a4deede81bf752fad959e, 0x3ff1fa00281f83f00320d2028a3c81810000, 0x35515e00381583551130d3048a3401810000)

def kind13 (d : Nat × Nat × Nat) (i : Nat) : Planar := planarOf ((d.1 >>> i) % 2)

/-- is column x (row y) of the block an even one in the plane? ox: the block's own column is odd -/
def evenAt (o : Bool) (x : Nat) : Bool := (x % 2 == 0) != o

/-- One step inside the block. The street in the middle gets a (row) and b (column) from outside, all other streets nothing. -/
def in13h (oy : Bool) (a : Bool) (h : Nat) (x y : Nat) : Bool :=
  if evenAt oy y then (if x = 0 then y == 6 && a else h.testBit (13 * y + (x - 1))) else (if x = 12 then y == 6 && a else h.testBit (13 * y + (x + 1)))
def in13v (ox : Bool) (b : Bool) (v : Nat) (x y : Nat) : Bool :=
  if evenAt ox x then (if y = 0 then x == 6 && b else v.testBit (13 * (y - 1) + x)) else (if y = 12 then x == 6 && b else v.testBit (13 * (y + 1) + x))

def out13 (d : Nat × Nat × Nat) (ox oy a b : Bool) (s : Nat × Nat) (i : Nat) : Tile Planar :=
  tileOut Planar.out (evenAt ox (i % 13) == evenAt oy (i / 13)) (kind13 d i) (in13h oy a s.1 (i % 13) (i / 13)) (in13v ox b s.2 (i % 13) (i / 13))

def step13 (d : Nat × Nat × Nat) (ox oy a b : Bool) (s : Nat × Nat) : Nat × Nat :=
  (digits (fun i => (out13 d ox oy a b s i).h) 169, digits (fun i => (out13 d ox oy a b s i).v) 169)

/-! ### A fast step
The whole square as two numbers, one step as a few operations on them. Lean's kernel computes these quickly; `fast13_eq` says that it is the same step. -/

def full13 : Nat := 2 ^ 169 - 1

/-- the tiles that read their row input from the tile to the west -/
def eastIn (oy : Bool) : Nat :=
  if oy then 0xfff0003ffc000fff0003ffc000fff0003ffc000
  else 0x1ffe0007ff8001ffe0007ff8001ffe0007ff8001ffe
/-- the tiles that read their row input from the tile to the east -/
def westIn (oy : Bool) : Nat :=
  if oy then 0xfff0003ffc000fff0003ffc000fff0003ffc000fff
  else 0x7ff8001ffe0007ff8001ffe0007ff8001ffe000
/-- the tile where the row input of the square enters -/
def entryH (oy : Bool) : Nat :=
  if oy then 0x40000000000000000000000
  else 0x40000000000000000000
/-- the tiles that read their column input from the tile to the north -/
def southIn (ox : Bool) : Nat :=
  if ox then 0xaaa5552aa9554aaa5552aa9554aaa5552aa9554000
  else 0x1555aaad556aab555aaad556aab555aaad556aaa000
/-- the tiles that read their column input from the tile to the south -/
def northIn (ox : Bool) : Nat :=
  if ox then 0xaaad556aab555aaad556aab555aaad556aab555
  else 0x5552aa9554aaa5552aa9554aaa5552aa9554aaa
/-- the tile where the column input of the square enters -/
def entryV (ox : Bool) : Nat :=
  if ox then 0x40000000000000000000000000000000000000000
  else 0x40
/-- the tiles whose main input comes along the row -/
def rowMain (o : Bool) : Nat :=
  if o then 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  else 0x1555555555555555555555555555555555555555555

theorem eastIn_eq : ∀ oy, eastIn oy = digits (fun i => evenAt oy (i / 13) && (i % 13 != 0)) 169 := by decide +kernel
theorem westIn_eq : ∀ oy, westIn oy = digits (fun i => !evenAt oy (i / 13) && (i % 13 != 12)) 169 := by decide +kernel
theorem entryH_eq : ∀ oy, entryH oy = digits (fun i => i / 13 == 6 && ((evenAt oy (i / 13) && i % 13 == 0) || (!evenAt oy (i / 13) && i % 13 == 12))) 169 := by decide +kernel
theorem southIn_eq : ∀ ox, southIn ox = digits (fun i => evenAt ox (i % 13) && (i / 13 != 0)) 169 := by decide +kernel
theorem northIn_eq : ∀ ox, northIn ox = digits (fun i => !evenAt ox (i % 13) && (i / 13 != 12)) 169 := by decide +kernel
theorem entryV_eq : ∀ ox, entryV ox = digits (fun i => i % 13 == 6 && ((evenAt ox (i % 13) && i / 13 == 0) || (!evenAt ox (i % 13) && i / 13 == 12))) 169 := by decide +kernel
theorem rowMain_eq : ∀ ox oy, rowMain (ox != oy) = digits (fun i => evenAt ox (i % 13) == evenAt oy (i / 13)) 169 := by decide +kernel

/-- what every tile reads along its row, and along its column -/
def hin13 (oy a : Bool) (h : Nat) : Nat := ((h <<< 1) &&& eastIn oy) ||| ((h >>> 1) &&& westIn oy) ||| pick a (entryH oy)
def vin13 (ox b : Bool) (v : Nat) : Nat := ((v <<< 13) &&& southIn ox) ||| ((v >>> 13) &&& northIn ox) ||| pick b (entryV ox)

theorem hin13_bit (oy a : Bool) (h i : Nat) (hi : i < 169) : (hin13 oy a h).testBit i = in13h oy a h (i % 13) (i / 13) := by
  have e := Nat.div_add_mod i 13
  have hx := Nat.mod_lt i (show 0 < 13 by decide)
  simp only [hin13, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_pick, eastIn_eq, westIn_eq, entryH_eq, testBit_digits _ _ _ hi, in13h]
  generalize i % 13 = x at *; generalize i / 13 = y at *
  cases hE : evenAt oy y
  · by_cases h0 : x = 12
    · subst h0; simp [Bool.and_comm]
    · have e1 : 1 + i = 13 * y + (x + 1) := by omega
      have b1 : (x == 12) = false := beq_eq_false_iff_ne.2 h0
      simp [e1, bne, b1, h0]
  · by_cases h0 : x = 0
    · subst h0; simp [Bool.and_comm]
    · have e1 : i - 1 = 13 * y + (x - 1) := by omega
      have e2 : 1 ≤ i := by omega
      have b1 : (x == 0) = false := beq_eq_false_iff_ne.2 h0
      simp [e1, e2, bne, b1, h0]

theorem vin13_bit (ox b : Bool) (v i : Nat) (hi : i < 169) : (vin13 ox b v).testBit i = in13v ox b v (i % 13) (i / 13) := by
  have e := Nat.div_add_mod i 13
  have hx := Nat.mod_lt i (show 0 < 13 by decide)
  simp only [vin13, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_pick, southIn_eq, northIn_eq, entryV_eq, testBit_digits _ _ _ hi, in13v]
  generalize i % 13 = x at *; generalize i / 13 = y at *
  cases hE : evenAt ox x
  · by_cases h0 : y = 12
    · subst h0; simp [Bool.and_comm]
    · have e1 : 13 + i = 13 * (y + 1) + x := by omega
      have b1 : (y == 12) = false := beq_eq_false_iff_ne.2 h0
      simp [e1, bne, b1, h0]
  · by_cases h0 : y = 0
    · subst h0; simp [Bool.and_comm]
    · have e1 : i - 13 = 13 * (y - 1) + x := by omega
      have e2 : 13 ≤ i := by omega
      have b1 : (y == 0) = false := beq_eq_false_iff_ne.2 h0
      simp [e1, e2, bne, b1, h0]

theorem kind13_eq (d : Nat × Nat × Nat) (i : Nat) : kind13 d i = if d.1.testBit i then .gate else .pass := by
  unfold kind13
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (d.1 / 2 ^ i) with h | h <;> simp [h, planarOf]

/-- One step of the square, all tiles at once. -/
def fast13 (d : Nat × Nat × Nat) (ox oy a b : Bool) (s : Nat × Nat) : Nat × Nat :=
  let hi := hin13 oy a s.1
  let vi := vin13 ox b s.2
  let p := rowMain (ox != oy)
  let q := p ^^^ full13
  let x := d.1 &&& hi &&& (vi ^^^ full13)
  let y := d.1 &&& vi &&& (hi ^^^ full13)
  let n := d.1 ^^^ full13
  ((p &&& x) ||| (q &&& n &&& hi) ||| (q &&& y), (p &&& n &&& vi) ||| (p &&& x) ||| (q &&& y))

theorem fast13_eq (d : Nat × Nat × Nat) (ox oy a b : Bool) (s : Nat × Nat) : fast13 d ox oy a b s = step13 d ox oy a b s := by
  have big : ∀ i, ¬ i < 169 → (rowMain (ox != oy)).testBit i = false := by
    intro i hi; rw [rowMain_eq]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (digits_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega)))
  have key : ∀ i, i < 169 → ((fast13 d ox oy a b s).1.testBit i = (out13 d ox oy a b s i).h ∧ (fast13 d ox oy a b s).2.testBit i = (out13 d ox oy a b s i).v) := by
    intro i hi
    simp only [fast13, full13, out13, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi, decide_true, hin13_bit _ _ _ _ hi, vin13_bit _ _ _ _ hi,
      rowMain_eq, testBit_digits _ _ _ hi, kind13_eq]
    cases (evenAt ox (i % 13) == evenAt oy (i / 13)) <;> cases d.1.testBit i <;> cases in13h oy a s.1 (i % 13) (i / 13) <;> cases in13v ox b s.2 (i % 13) (i / 13) <;> exact ⟨rfl, rfl⟩
  have none : ∀ i, ¬ i < 169 → ((fast13 d ox oy a b s).1.testBit i = false ∧ (fast13 d ox oy a b s).2.testBit i = false) := by
    intro i hi
    simp only [fast13, full13, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, big i hi, hi, decide_false]
    simp
  refine Prod.ext (Nat.eq_of_testBit_eq fun i => ?_) (Nat.eq_of_testBit_eq fun i => ?_)
  · by_cases hi : i < 169
    · rw [(key i hi).1]; exact (testBit_digits (fun i => (out13 d ox oy a b s i).h) 169 i hi).symm
    · rw [(none i hi).1]; exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (digits_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · by_cases hi : i < 169
    · rw [(key i hi).2]; exact (testBit_digits (fun i => (out13 d ox oy a b s i).v) 169 i hi).symm
    · rw [(none i hi).2]; exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (digits_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- where the outputs leave -/
def exX (oy : Bool) : Nat := if oy then 0 else 12
def exY (ox : Bool) : Nat := if ox then 0 else 12

/-- The picture of a block that shows the bits p (along the row) and q (along the column).
The output in the main direction (the row if ox = oy, else the column) is shown by both bits of its exit tile. -/
def show13 (d : Nat × Nat × Nat) (ox oy p q : Bool) : Nat × Nat :=
  (d.2.1 ^^^ (if p then 2 ^ (13 * 6 + exX oy) else 0) ^^^ (if q && (ox != oy) then 2 ^ (13 * exY ox + 6) else 0),
   d.2.2 ^^^ (if q then 2 ^ (13 * exY ox + 6) else 0) ^^^ (if p && (ox == oy) then 2 ^ (13 * 6 + exX oy) else 0))

/-- A round starts from the picture that shows p and q; the inputs a and b arrive in the first step only. -/
def run13 (d : Nat × Nat × Nat) (ox oy p q a b : Bool) : Nat → Nat × Nat
  | 0 => show13 d ox oy p q
  | t + 1 => step13 d ox oy (t == 0 && a) (t == 0 && b) (run13 d ox oy p q a b t)

/-- what leaves the block is p along the middle row and q along the middle column, and nothing else -/
def leaves13 (ox oy : Bool) (s : Nat × Nat) (p q : Bool) : Bool :=
  (List.range 13).all fun y => (s.1.testBit (13 * y + (if evenAt oy y then 12 else 0)) == (y == 6 && p)) && (s.2.testBit (13 * (if evenAt ox y then 12 else 0) + y) == (y == 6 && q))

/-- n more steps from state s, nothing leaving, ending in state z; computed with the fast step -/
def ends13 (d : Nat × Nat × Nat) (ox oy : Bool) (z : Nat × Nat) : Nat → Nat × Nat → Bool
  | 0, s => s.1 == z.1 && s.2 == z.2
  | n + 1, s => leaves13 ox oy s false false && ends13 d ox oy z n (fast13 d ox oy false false s)

def works13 (k : Full) (ox oy p q a b : Bool) : Bool :=
  let d := cell13 k ox oy
  let r := tileOut Full.out (ox == oy) k a b
  leaves13 ox oy (show13 d ox oy p q) p q && ends13 d ox oy (show13 d ox oy r.h r.v) 20 (fast13 d ox oy a b (show13 d ox oy p q))

set_option Elab.async false
set_option maxRecDepth 100000
theorem works_cross : ∀ ox oy p q a b, works13 .cross ox oy p q a b = true := by decide +kernel
theorem works_forkA : ∀ ox oy p q a b, works13 .forkA ox oy p q a b = true := by decide +kernel
theorem works_forkB : ∀ ox oy p q a b, works13 .forkB ox oy p q a b = true := by decide +kernel
theorem works_andA : ∀ ox oy p q a b, works13 .andA ox oy p q a b = true := by decide +kernel
theorem works_andB : ∀ ox oy p q a b, works13 .andB ox oy p q a b = true := by decide +kernel
theorem works_joinA : ∀ ox oy p q a b, works13 .joinA ox oy p q a b = true := by decide +kernel
theorem works_joinB : ∀ ox oy p q a b, works13 .joinB ox oy p q a b = true := by decide +kernel
theorem works_onlyA : ∀ ox oy p q a b, works13 .onlyA ox oy p q a b = true := by decide +kernel
theorem works_onlyB : ∀ ox oy p q a b, works13 .onlyB ox oy p q a b = true := by decide +kernel
theorem works_turnA : ∀ ox oy p q a b, works13 .turnA ox oy p q a b = true := by decide +kernel
theorem works_turnB : ∀ ox oy p q a b, works13 .turnB ox oy p q a b = true := by decide +kernel

theorem works_all (k : Full) (ox oy p q a b : Bool) : works13 k ox oy p q a b = true := by
  cases k
  · exact works_cross ox oy p q a b
  · exact works_forkA ox oy p q a b
  · exact works_forkB ox oy p q a b
  · exact works_andA ox oy p q a b
  · exact works_andB ox oy p q a b
  · exact works_joinA ox oy p q a b
  · exact works_joinB ox oy p q a b
  · exact works_onlyA ox oy p q a b
  · exact works_onlyB ox oy p q a b
  · exact works_turnA ox oy p q a b
  · exact works_turnB ox oy p q a b

/-! ### Side by side -/

theorem ends13_sound (d : Nat × Nat × Nat) (ox oy p q a b : Bool) (z : Nat × Nat) : ∀ n t, 1 ≤ t → ends13 d ox oy z n (run13 d ox oy p q a b t) = true →
    (∀ k, t ≤ k → k < t + n → leaves13 ox oy (run13 d ox oy p q a b k) false false = true) ∧ run13 d ox oy p q a b (t + n) = z := by
  intro n
  induction n with
  | zero =>
    intro t _ h
    simp only [ends13, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨fun k h1 h2 => by omega, Prod.ext h.1 h.2⟩
  | succ n ih =>
    intro t ht h
    simp only [ends13, Bool.and_eq_true] at h
    have e : fast13 d ox oy false false (run13 d ox oy p q a b t) = run13 d ox oy p q a b (t + 1) := by
      rw [fast13_eq]; simp only [run13, show (t == 0) = false by simp; omega, Bool.false_and]
    rw [e] at h
    obtain ⟨g1, g2⟩ := ih (t + 1) (by omega) h.2
    refine ⟨fun k h1 h2 => ?_, by rw [← g2]; congr 1; omega⟩
    by_cases hk : k = t
    · subst hk; exact h.1
    · exact g1 k (by omega) (by omega)

/-- At every time of a round the block lets out its shown bits at time 0 and nothing afterwards; after 21 steps it shows the new bits. -/
theorem run13_ok (k : Full) (ox oy p q a b : Bool) :
    (∀ t, t < 21 → leaves13 ox oy (run13 (cell13 k ox oy) ox oy p q a b t) (t == 0 && p) (t == 0 && q) = true) ∧
    run13 (cell13 k ox oy) ox oy p q a b 21 = show13 (cell13 k ox oy) ox oy (tileOut Full.out (ox == oy) k a b).h (tileOut Full.out (ox == oy) k a b).v := by
  have w := works_all k ox oy p q a b
  simp only [works13, Bool.and_eq_true] at w
  have e : fast13 (cell13 k ox oy) ox oy a b (show13 (cell13 k ox oy) ox oy p q) = run13 (cell13 k ox oy) ox oy p q a b 1 := by rw [fast13_eq]; simp [run13]
  rw [e] at w
  obtain ⟨g1, g2⟩ := ends13_sound _ ox oy p q a b _ 20 1 (by omega) w.2
  refine ⟨fun t ht => ?_, g2⟩
  cases t with
  | zero => simpa [run13] using w.1
  | succ t =>
    have := g1 (t + 1) (by omega) (by omega)
    simpa using this

theorem leaves_h {ox oy : Bool} {s : Nat × Nat} {p q : Bool} (h : leaves13 ox oy s p q = true) (y : Nat) (hy : y < 13) :
    s.1.testBit (13 * y + (if evenAt oy y then 12 else 0)) = (y == 6 && p) := by
  simp only [leaves13, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact (h y hy).1
theorem leaves_v {ox oy : Bool} {s : Nat × Nat} {p q : Bool} (h : leaves13 ox oy s p q = true) (x : Nat) (hx : x < 13) :
    s.2.testBit (13 * (if evenAt ox x then 12 else 0) + x) = (x == 6 && q) := by
  simp only [leaves13, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact (h x hx).2

section
variable (c : Config (Tile Full))

/-- what tile (x, y) reads -/
def rowIn (x y : Int) : Bool := if y % 2 = 0 then (c (x - 1) y).h else (c (x + 1) y).h
def colIn (x y : Int) : Bool := if x % 2 = 0 then (c x (y - 1)).v else (c x (y + 1)).v

def oddB (x : Int) : Bool := x % 2 == 1

/-- block (X, Y) at time t, tile (lx, ly) -/
def block13 (X Y : Int) (t : Nat) (lx ly : Nat) : Tile Planar :=
  let d := cell13 (c X Y).kind (oddB X) (oddB Y)
  let s := run13 d (oddB X) (oddB Y) (c X Y).h (c X Y).v (rowIn c X Y) (colIn c X Y) t
  ⟨kind13 d (13 * ly + lx), s.1.testBit (13 * ly + lx), s.2.testBit (13 * ly + lx)⟩

def plane13 (t : Nat) : Config (Tile Planar) := fun x y => block13 c (x / 13) (y / 13) t (x % 13).toNat (y % 13).toNat

theorem even13 (y : Int) : evenAt (oddB (y / 13)) (y % 13).toNat = (y % 2 == 0) := by
  have h : ((y % 13).toNat % 2 = 0) ↔ ((y % 13) % 2 = 0) := by omega
  rcases (show (y / 13) % 2 = 0 ∨ (y / 13) % 2 = 1 by omega) with a | a <;> rcases (show (y % 13) % 2 = 0 ∨ (y % 13) % 2 = 1 by omega) with b | b
  · rw [show (y % 2 == 0) = true by simp; omega]; simp [evenAt, oddB, a, h.2 b]
  · rw [show (y % 2 == 0) = false by simp; omega]; simp [evenAt, oddB, a, show (y % 13).toNat % 2 = 1 by omega]
  · rw [show (y % 2 == 0) = false by simp; omega]; simp [evenAt, oddB, a, h.2 b]
  · rw [show (y % 2 == 0) = true by simp; omega]; simp [evenAt, oddB, a, show (y % 13).toNat % 2 = 1 by omega]

/-- the state of block (X, Y) at time t -/
abbrev st (X Y : Int) (t : Nat) : Nat × Nat :=
  run13 (cell13 (c X Y).kind (oddB X) (oddB Y)) (oddB X) (oddB Y) (c X Y).h (c X Y).v (rowIn c X Y) (colIn c X Y) t

theorem st_ok (X Y : Int) (t : Nat) (ht : t < 21) : leaves13 (oddB X) (oddB Y) (st c X Y t) (t == 0 && (c X Y).h) (t == 0 && (c X Y).v) = true :=
  (run13_ok (c X Y).kind (oddB X) (oddB Y) (c X Y).h (c X Y).v (rowIn c X Y) (colIn c X Y)).1 t ht

theorem in_row (t : Nat) (ht : t < 21) (x y : Int) :
    (if y % 2 = 0 then (plane13 c t (x - 1) y).h else (plane13 c t (x + 1) y).h) =
    in13h (oddB (y / 13)) (t == 0 && rowIn c (x / 13) (y / 13)) (st c (x / 13) (y / 13) t).1 (x % 13).toNat (y % 13).toNat := by
  have ev := even13 y
  have hy : (y % 13).toNat < 13 := by omega
  by_cases e : y % 2 = 0
  · have ev : evenAt (oddB (y / 13)) (y % 13).toNat = true := by rw [ev]; simpa using e
    rw [ite_eq_left e]; simp only [in13h, ev, ite_true]
    rcases split_pred x 13 (by omega) with ⟨k, a, b⟩ | ⟨k, a, b⟩
    · rw [ite_eq_right (by omega)]
      simp only [plane13, block13, a, b, show (x % 13 - 1).toNat = (x % 13).toNat - 1 by omega]
    · rw [ite_eq_left (by omega)]
      simp only [plane13, block13, a, b, show ((13 : Int) - 1).toNat = 12 by rfl]
      have q := leaves_h (st_ok c (x / 13 - 1) (y / 13) t ht) _ hy
      rw [ev] at q; simp only [ite_true] at q
      rw [q]
      cases o : oddB (y / 13) with
      | false =>
        rw [show rowIn c (x / 13) (y / 13) = (c (x / 13 - 1) (y / 13)).h by simp only [rowIn]; rw [ite_eq_left (by simp [oddB] at o; omega)]]
      | true =>
        rw [o] at ev; simp only [evenAt] at ev; simp at ev
        have h2 : ((y % 13).toNat == 6) = false := by simp; omega
        rw [h2]; simp
  · have ev : evenAt (oddB (y / 13)) (y % 13).toNat = false := by rw [ev]; simpa using e
    rw [ite_eq_right e]; simp only [in13h, ev, Bool.false_eq_true, ite_false]
    rcases split_succ x 13 (by omega) with ⟨k, a, b⟩ | ⟨k, a, b⟩
    · rw [ite_eq_right (by omega)]
      simp only [plane13, block13, a, b, show (x % 13 + 1).toNat = (x % 13).toNat + 1 by omega]
    · rw [ite_eq_left (by omega)]
      simp only [plane13, block13, a, b, show (0 : Int).toNat = 0 by rfl]
      have q := leaves_h (st_ok c (x / 13 + 1) (y / 13) t ht) _ hy
      rw [ev] at q; simp only [Bool.false_eq_true, ite_false] at q
      rw [q]
      cases o : oddB (y / 13) with
      | true =>
        rw [show rowIn c (x / 13) (y / 13) = (c (x / 13 + 1) (y / 13)).h by simp only [rowIn]; rw [ite_eq_right (by simp [oddB] at o; omega)]]
      | false =>
        rw [o] at ev; simp only [evenAt] at ev; simp at ev
        have h2 : ((y % 13).toNat == 6) = false := by simp; omega
        rw [h2]; simp

theorem in_col (t : Nat) (ht : t < 21) (x y : Int) :
    (if x % 2 = 0 then (plane13 c t x (y - 1)).v else (plane13 c t x (y + 1)).v) =
    in13v (oddB (x / 13)) (t == 0 && colIn c (x / 13) (y / 13)) (st c (x / 13) (y / 13) t).2 (x % 13).toNat (y % 13).toNat := by
  have ev := even13 x
  have hx : (x % 13).toNat < 13 := by omega
  by_cases e : x % 2 = 0
  · have ev : evenAt (oddB (x / 13)) (x % 13).toNat = true := by rw [ev]; simpa using e
    rw [ite_eq_left e]; simp only [in13v, ev, ite_true]
    rcases split_pred y 13 (by omega) with ⟨k, a, b⟩ | ⟨k, a, b⟩
    · rw [ite_eq_right (by omega)]
      simp only [plane13, block13, a, b, show (y % 13 - 1).toNat = (y % 13).toNat - 1 by omega]
    · rw [ite_eq_left (by omega)]
      simp only [plane13, block13, a, b, show ((13 : Int) - 1).toNat = 12 by rfl]
      have q := leaves_v (st_ok c (x / 13) (y / 13 - 1) t ht) _ hx
      rw [ev] at q; simp only [ite_true] at q
      rw [q]
      cases o : oddB (x / 13) with
      | false =>
        rw [show colIn c (x / 13) (y / 13) = (c (x / 13) (y / 13 - 1)).v by simp only [colIn]; rw [ite_eq_left (by simp [oddB] at o; omega)]]
      | true =>
        rw [o] at ev; simp only [evenAt] at ev; simp at ev
        have h2 : ((x % 13).toNat == 6) = false := by simp; omega
        rw [h2]; simp
  · have ev : evenAt (oddB (x / 13)) (x % 13).toNat = false := by rw [ev]; simpa using e
    rw [ite_eq_right e]; simp only [in13v, ev, Bool.false_eq_true, ite_false]
    rcases split_succ y 13 (by omega) with ⟨k, a, b⟩ | ⟨k, a, b⟩
    · rw [ite_eq_right (by omega)]
      simp only [plane13, block13, a, b, show (y % 13 + 1).toNat = (y % 13).toNat + 1 by omega]
    · rw [ite_eq_left (by omega)]
      simp only [plane13, block13, a, b, show (0 : Int).toNat = 0 by rfl]
      have q := leaves_v (st_ok c (x / 13) (y / 13 + 1) t ht) _ hx
      rw [ev] at q; simp only [Bool.false_eq_true, ite_false] at q
      rw [q]
      cases o : oddB (x / 13) with
      | true =>
        rw [show colIn c (x / 13) (y / 13) = (c (x / 13) (y / 13 + 1)).v by simp only [colIn]; rw [ite_eq_right (by simp [oddB] at o; omega)]]
      | false =>
        rw [o] at ev; simp only [evenAt] at ev; simp at ev
        have h2 : ((x % 13).toNat == 6) = false := by simp; omega
        rw [h2]; simp

theorem plane13_step (t : Nat) (ht : t < 21) : streetStep Planar.out (plane13 c t) = plane13 c (t + 1) := by
  funext x y
  have hy : (y % 13).toNat < 13 := by omega
  have hx : (x % 13).toNat < 13 := by omega
  have e1 : (13 * (y % 13).toNat + (x % 13).toNat) % 13 = (x % 13).toNat := by omega
  have e2 : (13 * (y % 13).toNat + (x % 13).toNat) / 13 = (y % 13).toNat := by omega
  have par : ((x + y) % 2 == 0) = (evenAt (oddB (x / 13)) (x % 13).toNat == evenAt (oddB (y / 13)) (y % 13).toNat) := by
    rw [even13, even13]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with a | a <;> rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with b | b <;> simp [a, b] <;> omega
  show tileOut Planar.out _ (plane13 c t x y).kind _ _ = _
  rw [in_row c t ht, in_col c t ht, par]
  simp only [plane13, block13, run13, step13]
  rw [testBit_digits _ 169 _ (by omega), testBit_digits _ 169 _ (by omega)]
  simp only [out13, e1, e2]
  cases (evenAt (oddB (x / 13)) (x % 13).toNat == evenAt (oddB (y / 13)) (y % 13).toNat) <;> rfl

theorem plane13_end : plane13 c 21 = plane13 (streetStep Full.out c) 0 := by
  funext x y
  have par : (oddB (x / 13) == oddB (y / 13)) = ((x / 13 + y / 13) % 2 == 0) := by
    simp only [oddB]
    rcases (show (x / 13) % 2 = 0 ∨ (x / 13) % 2 = 1 by omega) with a | a <;> rcases (show (y / 13) % 2 = 0 ∨ (y / 13) % 2 = 1 by omega) with b | b <;> simp [a, b] <;> omega
  have r := (run13_ok (c (x / 13) (y / 13)).kind (oddB (x / 13)) (oddB (y / 13)) (c (x / 13) (y / 13)).h (c (x / 13) (y / 13)).v (rowIn c (x / 13) (y / 13)) (colIn c (x / 13) (y / 13))).2
  rw [par] at r
  have s : tileOut Full.out ((x / 13 + y / 13) % 2 == 0) (c (x / 13) (y / 13)).kind (rowIn c (x / 13) (y / 13)) (colIn c (x / 13) (y / 13)) = streetStep Full.out c (x / 13) (y / 13) := rfl
  have kd : (streetStep Full.out c (x / 13) (y / 13)).kind = (c (x / 13) (y / 13)).kind := by
    rw [← s]; simp only [tileOut]; split <;> rfl
  simp only [plane13, block13, r, s, kd]
  rfl

theorem plane13_run : ∀ (k t : Nat), t + k ≤ 21 → iter (Street Planar.out).step k (quads (plane13 c t)) = quads (plane13 c (t + k)) := by
  intro k
  induction k with
  | zero => intro t _; rfl
  | succ k ih =>
    intro t h
    simp only [iter]
    rw [quads_step, plane13_step c t (by omega), ih (t + 1) (by omega)]
    congr 2; omega
end

/-- the start picture of a tile -/
def pat13 (ox oy : Bool) (q : Tile Full) (lx ly : Nat) : Tile Planar :=
  let d := cell13 q.kind ox oy
  ⟨kind13 d (13 * ly + lx), (show13 d ox oy q.h q.v).1.testBit (13 * ly + lx), (show13 d ox oy q.h q.v).2.testBit (13 * ly + lx)⟩

theorem plane13_zero (c : Config (Tile Full)) (x y : Int) : plane13 c 0 x y = pat13 (oddB (x / 13)) (oddB (y / 13)) (c (x / 13) (y / 13)) (x % 13).toNat (y % 13).toNat := rfl

/-- different kinds have different blocks -/
theorem kinds_differ : ∀ (ox oy : Bool) (k k' : Full), (∀ y < 13, ∀ x < 13, kind13 (cell13 k ox oy) (13 * y + x) = kind13 (cell13 k' ox oy) (13 * y + x)) → k = k' := by
  intro ox oy k k'
  cases ox <;> cases oy <;> cases k <;> cases k' <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide +kernel))

/-- the two shown bits can be read at the exits -/
theorem shows : ∀ (ox oy : Bool) (k : Full) (p q : Bool),
    (show13 (cell13 k ox oy) ox oy p q).1.testBit (13 * 6 + exX oy) = p ∧ (show13 (cell13 k ox oy) ox oy p q).2.testBit (13 * exY ox + 6) = q := by
  intro ox oy k p q
  cases ox <;> cases oy <;> cases k <;> cases p <;> cases q <;> decide +kernel

theorem pat13_inj (ox oy : Bool) (p q : Tile Full) (h : ∀ x y : Nat, x < 13 → y < 13 → pat13 ox oy p x y = pat13 ox oy q x y) : p = q := by
  have k : p.kind = q.kind := kinds_differ ox oy _ _ fun y hy x hx => congrArg Tile.kind (h x y hx hy)
  have a : (show13 (cell13 p.kind ox oy) ox oy p.h p.v).1.testBit (13 * 6 + exX oy) = (show13 (cell13 q.kind ox oy) ox oy q.h q.v).1.testBit (13 * 6 + exX oy) :=
    congrArg Tile.h (h (exX oy) 6 (by cases oy <;> decide) (by omega))
  have b : (show13 (cell13 p.kind ox oy) ox oy p.h p.v).2.testBit (13 * exY ox + 6) = (show13 (cell13 q.kind ox oy) ox oy q.h q.v).2.testBit (13 * exY ox + 6) :=
    congrArg Tile.v (h 6 (exY ox) (by omega) (by cases ox <;> decide))
  rw [(shows ox oy p.kind p.h p.v).1, (shows ox oy q.kind q.h q.v).1] at a
  rw [(shows ox oy p.kind p.h p.v).2, (shows ox oy q.kind q.h q.v).2] at b
  cases p; cases q; simp only at k a b; subst k a b; rfl

/-- **Lemma 3.** U simulates the street automaton with crossings. -/
theorem planar_simulates_full : Simulates (Street Planar.out) (Street Full.out) := by
  let φ : Quad Full → Int → Int → Quad Planar := fun q i j a b =>
    let x := 2 * i + (if a then 1 else 0)
    let y := 2 * j + (if b then 1 else 0)
    pat13 (oddB (x / 13)) (oddB (y / 13)) (q (oddB (x / 13)) (oddB (y / 13))) (x % 13).toNat (y % 13).toNat
  have key : ∀ d : Config (Tile Full), quads (plane13 d 0) = enc 13 φ (quads d) := by
    intro d; funext x y a b
    have A : (0 : Int) ≤ (if a then 1 else 0) ∧ (if a then (1 : Int) else 0) < 2 := by cases a <;> simp
    have B : (0 : Int) ≤ (if b then 1 else 0) ∧ (if b then (1 : Int) else 0) < 2 := by cases b <;> simp
    simp only [quads, plane13_zero, enc, φ]
    generalize (if a then (1 : Int) else 0) = a' at *
    generalize (if b then (1 : Int) else 0) = b' at *
    have o : ∀ (x a' : Int), 0 ≤ a' → a' < 2 → oddB ((2 * x + a') / 13) = oddB ((2 * (x % 13) + a') / 13) ∧ (2 * x + a') % 13 = (2 * (x % 13) + a') % 13 ∧
        (2 * x + a') / 13 = 2 * (x / 13) + (if oddB ((2 * (x % 13) + a') / 13) then 1 else 0) := by
      intro x a' h0 h1
      have e : (2 * x + a') / 13 = 2 * (x / 13) + (2 * (x % 13) + a') / 13 := by omega
      have l : (2 * (x % 13) + a') / 13 = 0 ∨ (2 * (x % 13) + a') / 13 = 1 := by omega
      refine ⟨?_, by omega, ?_⟩
      · simp only [oddB]; congr 1; omega
      · rw [e]; rcases l with l | l <;> rw [l] <;> rfl
    obtain ⟨x1, x2, x3⟩ := o x a' A.1 A.2
    obtain ⟨y1, y2, y3⟩ := o y b' B.1 B.2
    rw [x1, y1, x2, y2, x3, y3]
  refine ⟨13, 21, φ, by omega, by omega, ?_, ?_⟩
  · intro s t h
    funext ox oy
    apply pat13_inj ox oy
    intro x y hx hy
    let X : Int := (if ox then 13 else 0) + x
    let Y : Int := (if oy then 13 else 0) + y
    have hX : X / 13 = (if ox then 1 else 0) ∧ X % 13 = x ∧ 0 ≤ X ∧ X < 26 := by simp only [X]; cases ox <;> simp <;> omega
    have hY : Y / 13 = (if oy then 1 else 0) ∧ Y % 13 = y ∧ 0 ≤ Y ∧ Y < 26 := by simp only [Y]; cases oy <;> simp <;> omega
    have e := congrFun (congrFun (h (X / 2) (Y / 2) (by omega) (by omega) (by omega) (by omega)) (oddB X)) (oddB Y)
    have rX : 2 * (X / 2) + (if oddB X then 1 else 0) = X := by
      rcases (show X % 2 = 0 ∨ X % 2 = 1 by omega) with a | a <;> simp [oddB, a] <;> omega
    have rY : 2 * (Y / 2) + (if oddB Y then 1 else 0) = Y := by
      rcases (show Y % 2 = 0 ∨ Y % 2 = 1 by omega) with a | a <;> simp [oddB, a] <;> omega
    have oX : oddB (X / 13) = ox := by rw [hX.1]; cases ox <;> rfl
    have oY : oddB (Y / 13) = oy := by rw [hY.1]; cases oy <;> rfl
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
    have run := plane13_run d 21 0 (by omega)
    rw [Nat.zero_add, plane13_end, key, key, hd, ← quads_step, hd] at run
    exact run

/-- **Theorem C.** U is intrinsically universal. -/
theorem planar_universal : IntrinsicallyUniversal (Street Planar.out) := street_universal.of_simulates planar_simulates_full

#print axioms planar_simulates_full
#print axioms planar_universal
end CA
