import TuringProgram

/-! One work tape stores binary counters in parallel tracks. Each symbol
contains one bit per register, least significant column at the origin.
An unallocated column is blank. Carry, borrow and comparison each need
one bit of finite control. -/
namespace Detector.TM.Tracks

abbrev Sym (n : Nat) := Option (Fin n → Bool)

private def column (n : Nat) (v : Regs) (j : Nat) : Fin n → Bool :=
  fun x => (v x.val).testBit j

private def tape (n k : Nat) (v : Regs) (j : Nat) : Sym n :=
  if j < k then some (column n v j) else none

def data (n k i : Nat) (v : Regs) : Data (Sym n) :=
  ⟨i,0,tape n k v⟩

private def get (n x : Nat) (a : Fin n → Bool) : Bool :=
  if h : x < n then a ⟨x,h⟩ else false

def low (n x : Nat) (a : Sym n) : Bool :=
  match a with | some b => get n x b | none => false

theorem data_empty (n : Nat) : data n 0 0 (fun _ => 0) = empty none := by
  simp [data,empty]
  funext j
  simp [tape]

theorem data_input (n k i : Nat) (v : Regs) : (data n k i v).input = i := rfl

variable {n k i K d j : Nat} {v : Regs} {op : Op} {w : List Bool}

theorem low_data {x : Nat} (hx : x < n) (bk : ∀ j, v j < 2^k) :
    low n x ((data n k i v).tape 0) = (v x % 2 == 1) := by
  by_cases h : 0 < k
  · apply Bool.eq_iff_iff.mpr; simp [data,tape,h,low,get,hx,column,Nat.testBit_zero]
  · have e : k = 0 := by omega
    have z : v x = 0 := by have := bk x; rw [e,Nat.pow_zero] at this; omega
    simp [data,tape,h,low,z]

private def initial : Op → Bool
  | .one => true
  | _ => false

/-- A single column, taking a carry or borrow and producing a bit and
the outgoing carry or borrow. A comparison clears the destination on
this sweep and supplies its low bit on return. -/
private def digit (op : Op) (c : Bool) (a : Nat → Bool) : Bool × Bool :=
  match op with
  | .zero => (false,false)
  | .one => (c,false)
  | .copy x => (a x,false)
  | .add x y =>
    let s := (a x).toNat + (a y).toNat + c.toNat
    (decide (s % 2 = 1),decide (2 ≤ s))
  | .sub x y =>
    let b := (a y).toNat + c.toNat
    (decide ((2+(a x).toNat-b) % 2 = 1),decide ((a x).toNat < b))
  | .band x y => (a x && a y,false)
  | .lt x y => (false,decide ((a x).toNat < (a y).toNat + c.toNat))

private def result (op : Op) (v : Regs) :=
  match op with
  | .lt _ _ => 0
  | _ => op.eval v

private def extend (op : Op) (c : Bool) : Bool :=
  match op with | .one | .add _ _ => c | _ => false

private def mark (op : Op) (c : Bool) : Bool :=
  match op with | .lt _ _ => c | _ => false

/-- The carry or borrow relates the unscanned high portions of the
operands to the high portion of the answer. -/
private def Inv (op : Op) (v : Regs) (j : Nat) (c : Bool) : Prop :=
  match op with
  | .one => 1 / 2^j = c.toNat
  | .add x y => (v x + v y) / 2^j = v x / 2^j + v y / 2^j + c.toNat
  | .sub x y => (v x - v y) / 2^j + v y / 2^j + c.toNat = v x / 2^j
  | .lt x y => (v x < v y ↔ v x / 2^j < v y / 2^j + c.toNat)
  | _ => True

private theorem init (hv : op.valid v) : Inv op v 0 (initial op) := by
  cases op <;> simp [Op.valid,Inv,initial] at * <;> omega

private theorem decideNat (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases hp : p <;> simp [hp]

private theorem correct (ho : op.bound < n) (c : Bool) (h : Inv op v j c) :
    let p := digit op c (fun x => get n x (column n v j))
    p.1 = (result op v).testBit j ∧ Inv op v (j+1) p.2 := by
  have readBit {x} (hx : x < n) : get n x (column n v j) = (v x).testBit j :=
    dif_pos hx
  cases op with
  | zero => simp [digit,result,Op.eval,Inv]
  | copy x => exact ⟨readBit ho,trivial⟩
  | band x y =>
    change max x y < n at ho
    simp only [digit,result,Op.eval,Inv,Nat.testBit_and,readBit (x:=x) (by omega),
      readBit (x:=y) (by omega),and_true]
  | one =>
    simp only [Inv,digit,result,Op.eval,Nat.pow_succ,←Nat.div_div_eq_div_mul,
      Nat.testBit_eq_decide_div_mod_eq] at *
    cases c <;> simp [h] at *
  | add x y | sub x y | lt x y =>
    change max x y < n at ho
    simp only [Inv,digit,result,Op.eval,Nat.pow_succ,←Nat.div_div_eq_div_mul,
      readBit (x:=x) (by omega),readBit (x:=y) (by omega),Nat.toNat_testBit] at h ⊢
    cases c <;> simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.zero_div,Nat.zero_mod,
      Bool.toNat_true,Bool.toNat_false] at h ⊢
    all_goals
      simp only [decide_eq_decide,decideNat]
      split <;> constructor <;> first | rfl | omega

private def replace (d : Nat) (b : Bool) (a : Fin n → Bool) : Fin n → Bool :=
  fun x => if x.val = d then b else a x

private def high (n d : Nat) (extra : Bool) : Sym n :=
  if extra then some (fun x => decide (x.val = d)) else none

private def finish (d : Nat) (set : Bool) (a : Sym n) : Sym n :=
  if set then a.map (replace d true) else a

/-- The five states are forward with or without carry, backward with or
without a final mark, and stop. -/
private abbrev State := Option (Bool ⊕ Bool)

private def table (n d : Nat) (op : Op) : Table State (Sym n) :=
  fun q _ origin a => match q with
  | none => none
  | some (.inl c) =>
    match a with
    | some bits =>
      let p := digit op c (fun x => get n x bits)
      some (some (.inl p.2),⟨some (replace d p.1 bits),.right,.stay,none⟩)
    | none =>
      some (some (.inr (mark op c)),⟨high n d (extend op c),.stay,.stay,none⟩)
  | some (.inr b) =>
    if origin then some (none,⟨finish d b a,.stay,.stay,none⟩)
    else some (q,⟨a,.left,.stay,none⟩)

def assign (n d : Nat) (op : Op) : Prog (Sym n) :=
  ⟨State,(Small.bool.sum Small.bool).option,table n d op,some (.inl (initial op))⟩

private def Final (k : Nat) (b : Bool) (z y : Nat) : Prop :=
  (b = false ∧ z = y) ∨ (b = true ∧ z = 0 ∧ y = 1 ∧ 0 < k)

private theorem last (bk : ∀ j, v j < 2^k) {c : Bool} (h : Inv op v k c) :
    result op v / 2^k = (extend op c).toNat ∧ Final k (mark op c) (result op v) (op.eval v) := by
  have top (x : Nat) := Nat.div_eq_of_lt (bk x)
  cases op with
  | lt x y =>
    simp only [Inv,top,Nat.zero_add] at h
    cases c with
    | false =>
      have hh : ¬ v x < v y := by simp at h; omega
      simp [result,extend,Final,mark,Op.eval,hh]
    | true =>
      have hh : v x < v y := h.mpr (by decide)
      have pos : 0 < k := by
        apply Decidable.byContradiction; intro h
        have low := bk y
        rw [show k = 0 by omega,Nat.pow_zero] at low
        omega
      simp [result,extend,Final,mark,Op.eval,hh,pos]
  | sub x y =>
    have le := Nat.lt_of_le_of_lt (Nat.sub_le (v x) (v y)) (bk x)
    simp [result,extend,Final,mark,Op.eval,Nat.div_eq_of_lt le]
  | band x y =>
    have le : v x &&& v y < 2^k := Nat.lt_of_le_of_lt Nat.and_le_left (bk x)
    simp [result,extend,Final,mark,Op.eval,Nat.div_eq_of_lt le]
  | zero | one | copy | add =>
    simp [Inv,top] at h
    simp [result,extend,Final,mark,Op.eval, *]

private theorem widen {z y : Nat} {e b : Bool} (hk : k ≤ K) (fits : y < 2^K)
    (h : z / 2^k = e.toNat) (hf : Final k b z y) :
    k + e.toNat ≤ K ∧ y < 2^(k + e.toNat) := by
  cases e with
  | false =>
    have hz : z < 2^k := Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) h
    simp only [Bool.toNat_false,Nat.add_zero]
    refine ⟨hk,?_⟩
    rcases hf with ⟨_,rfl⟩|⟨_,_,rfl,pos⟩
    · exact hz
    · exact Nat.lt_of_lt_of_le (by decide : 1 < 2^1)
        (Nat.pow_le_pow_right (by decide) pos)
  | true =>
    have eq : z = y := by
      rcases hf with ⟨_,eq⟩|⟨_,rfl,_⟩
      · exact eq
      · simp at h
    subst z
    have less : k < K := by
      apply Nat.lt_of_le_of_ne hk
      rintro rfl
      rw [Nat.div_eq_of_lt fits] at h
      contradiction
    refine ⟨less,?_⟩
    rw [Bool.toNat_true,Nat.pow_succ,Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (by rw [h]; decide)

private theorem replace_column (d z : Nat) :
    replace d (z.testBit j) (column n v j) = column n (put v d z) j := by
  funext x
  simp [replace,column,put]
  split <;> rfl

private theorem high_column (bk : ∀ j, v j < 2^k) {z : Nat} (hz : z / 2^k = 1) :
    high n d true = some (column n (put v d z) k) := by
  unfold high
  simp only [if_true]
  congr 1
  funext x
  by_cases e : x.val = d
  · simp [column,put,e,Nat.testBit_eq_decide_div_mod_eq,hz]
  · simp [column,put,e,Nat.testBit_lt_two_pow (bk x.val)]

/-- The j columns behind the head already encode the result. All
columns on or to its right still encode the original registers. -/
private def scan (n k i : Nat) (v : Regs) (d z j : Nat) : Data (Sym n) :=
  ⟨i,j,fun t => if t < j then tape n k (put v d z) t else tape n k v t⟩

private theorem scan_write (hi : i ≤ w.length+1) (hj : j < k) (z : Nat) :
    (scan n k i v d z j).apply w
      ⟨some (replace d (z.testBit j) (column n v j)),.right,.stay,none⟩ =
    scan n k i v d z (j+1) := by
  simp only [scan,Data.apply,Dir.move,Nat.min_eq_left hi,replace_column]
  congr 1
  funext t
  by_cases ht : t = j
  · subst t; simp [tape,hj]
  · simp only [if_neg ht,show t < j+1 ↔ t < j by omega]

private theorem scan_extend (hi : i ≤ w.length+1) (bk : ∀ j, v j < 2^k)
    {z : Nat} {e : Bool} (hz : z / 2^k = e.toNat) :
    (scan n k i v d z k).apply w ⟨high n d e,.stay,.stay,none⟩ =
    ⟨i,k,tape n (k + e.toNat) (put v d z)⟩ := by
  simp only [scan,Data.apply,Dir.move,Nat.min_eq_left hi]
  congr 1
  funext t
  rcases Nat.lt_trichotomy t k with lt|rfl|gt
  · simp [Nat.ne_of_lt lt,tape,lt,Nat.lt_of_lt_of_le lt (Nat.le_add_right _ e.toNat)]
  · cases e with
    | false => simp [tape,high]
    | true => simpa [tape] using (high_column (n:=n) (d:=d) bk hz)
  · have h : ¬ t < k + e.toNat := by cases e <;> simp <;> omega
    simp [tape,h,Nat.ne_of_gt gt,Nat.not_lt_of_ge (Nat.le_of_lt gt)]

private theorem final_write {b : Bool} {z y : Nat} (hf : Final k b z y)
    (hi : i ≤ w.length+1) :
    (data n k i (put v d z)).apply w
      ⟨finish d b (tape n k (put v d z) 0),.stay,.stay,none⟩ = data n k i (put v d y) := by
  simp only [data,Data.apply,Dir.move,Nat.min_eq_left hi]
  congr 1
  funext t
  rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl,hk⟩
  · by_cases ht : t = 0 <;> simp [finish,ht]
  by_cases ht : t = 0
  · subst t
    simp [tape,hk,finish]
    funext x
    unfold replace column put
    split <;> simp
  · simp [ht,tape]
    split
    · congr 1
      funext x
      unfold column put
      split
      · rw [Nat.zero_testBit,Nat.testBit_lt_two_pow]
        exact Nat.lt_of_lt_of_le (by decide : 1 < 2^1)
          (Nat.pow_le_pow_right (by decide) (by omega))
      · rfl
    · rfl

private theorem silent {q q' : State} {a b : Data (Sym n)} {write : Sym n} {dir : Dir}
    (pos : a.pos ≤ K)
    (ht : table n d op q (read w a.input) (decide (a.pos = 0)) (a.tape a.pos) =
      some (q',⟨write,dir,.stay,none⟩))
    (next : Drive (table n d op) w (K+1) q' (a.apply w ⟨write,dir,.stay,none⟩) [] b) :
    Drive (table n d op) w (K+1) q a [] b :=
  .step (out:=[]) (Nat.lt_succ_of_le pos) ht next

private theorem rewind {b : Bool} {z y : Nat} (hf : Final k b z y)
    (hi : i ≤ w.length+1) (hj : j ≤ K) :
    Drive (table n d op) w (K+1) (some (.inr b)) ⟨i,j,tape n k (put v d z)⟩ []
      (data n k i (put v d y)) := by
  induction j with
  | zero =>
    apply silent (q':=none) (write:=finish d b (tape n k (put v d z) 0))
      (dir:=.stay) hj rfl
    rw [show (⟨i,0,tape n k (put v d z)⟩ : Data (Sym n)) = data n k i (put v d z) from rfl]
    rw [final_write hf hi]
    exact .stop (Nat.zero_lt_succ _) rfl
  | succ j ih =>
    apply silent (q':=some (.inr b)) (write:=tape n k (put v d z) (j+1))
      (dir:=.left) hj rfl
    have restored (t : Nat → Sym n) :
        (⟨i,j+1,t⟩ : Data (Sym n)).apply w ⟨t (j+1),.left,.stay,none⟩ = ⟨i,j,t⟩ := by
      simp only [Data.apply,Dir.move,Nat.min_eq_left hi,Nat.add_sub_cancel]
      congr 1
      funext l
      split <;> simp_all
    rw [restored]
    exact ih (by omega)

private theorem forward (hi : i ≤ w.length+1) (ho : op.bound < n)
    (hk : k ≤ K) (bk : ∀ j, v j < 2^k) (fits : op.eval v < 2^K)
    (hj : j ≤ k) {c : Bool} (h : Inv op v j c) :
    ∃ k' ≤ K, (∀ t, put v d (op.eval v) t < 2^k') ∧
      Drive (table n d op) w (K+1) (some (.inl c)) (scan n k i v d (result op v) j)
        [] (data n k' i (put v d (op.eval v))) := by
  generalize ha : k-j = a
  induction a generalizing j c with
  | zero =>
    obtain rfl : j = k := by omega
    obtain ⟨hz,hf⟩ := last bk h
    obtain ⟨le,small⟩ := widen hk fits hz hf
    refine ⟨_,le,?_,?_⟩
    · intro t
      unfold put
      split
      · exact small
      · exact Nat.lt_of_lt_of_le (bk t)
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    apply silent (q':=some (.inr (mark op c))) (write:=high n d (extend op c)) (dir:=.stay)
      hk (by simp [table,scan,tape])
    rw [scan_extend hi bk hz]
    apply rewind _ hi hk
    rcases hf with e|⟨a,b,c,h⟩
    · exact .inl e
    · exact .inr ⟨a,b,c,by omega⟩
  | succ a ih =>
    have less : j < k := by omega
    let p := digit op c (fun x => get n x (column n v j))
    have ok : p.1 = (result op v).testBit j ∧ Inv op v (j+1) p.2 :=
      correct ho c h
    obtain ⟨l,le,bnd,run⟩ := ih (j:=j+1) (by omega) ok.2 (by omega)
    refine ⟨l,le,bnd,?_⟩
    apply silent (q':=some (.inl p.2)) (write:=some (replace d p.1 (column n v j)))
      (dir:=.right) (show j ≤ K by omega) (by simp [table,scan,tape,less,p])
    rw [ok.1,scan_write hi less]
    exact run

/-- The scan visits at most the k occupied columns and their first blank
successor. If the answer fits in K bits, no assignment ever allocates
more than K columns. Sources may alias the destination. -/
theorem assign_exec (w : List Bool) (hi : i ≤ w.length+1) (_hd : d < n)
    (ho : op.bound < n) (hv : op.valid v) (hk : k ≤ K) (bk : ∀ j, v j < 2^k)
    (fits : op.eval v < 2^K) :
    ∃ k' ≤ K, (∀ j, put v d (op.eval v) j < 2^k') ∧
      (assign n d op).Exec w (K+1) (data n k i v) [] (data n k' i (put v d (op.eval v))) := by
  have h := forward (d:=d) hi ho hk bk fits (Nat.zero_le _) (init hv)
  simpa only [assign,Prog.Exec,scan,data,Nat.not_lt_zero,if_false] using h

end Detector.TM.Tracks
