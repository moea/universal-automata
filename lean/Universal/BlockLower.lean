import Universal.Radius

/-! Lower bounds for exact simulation of one step of a labelled cross rule.
The same block table can be reused at different delays and translations only
for commuting targets. Two markers force noncommutation. A chain on
uniform configurations determines every block from the first two. -/
namespace CA.BlockLower

/-- A labelled table on the closed cross, in centre, west, east, north,
south order. The input alphabet can be smaller than the output alphabet. -/
abbrev Table (m q : Nat) := Fin m → Fin m → Fin m → Fin m → Fin m → Fin q

/-- As in `Runs`, with the encoded output translated by a fixed number
of host cells per round. The translation need not respect block edges. -/
def RunsDrift {A B : Type} (F : Config A → Config A) (G : Config B → Config B)
    (W : Int) (T : Nat) (dx dy : Int) : Prop :=
  ∃ φ : B → Config A, 0 < W ∧ 0 < T ∧ BlockInjective W φ ∧
    ∀ c x y, iter F T (enc W φ c) (x+dx) (y+dy) = enc W φ (G c) x y

theorem runsDrift_zero {A B : Type} {F : Config A → Config A} {G : Config B → Config B}
    {W : Int} {T : Nat} : RunsDrift F G W T 0 0 ↔ Runs F G W T := by
  simp only [RunsDrift, Runs, Int.add_zero, funext_iff]

/-- Regard one round, read in the translated frame, as a single global map. -/
private def sample {S : Type} (F : Config S → Config S) (g : Nat) (dx dy : Int)
    (c : Config S) : Config S := fun x y => iter F g c (x + dx) (y + dy)

private theorem runs_sample {A B : Type} {F : Config A → Config A} {G : Config B → Config B}
    {w g dx dy} : RunsDrift F G w g dx dy ↔ 0 < g ∧ Runs (sample F g dx dy) G w 1 := by
  simp only [RunsDrift, Runs, sample, iter, funext_iff, Nat.zero_lt_succ, true_and]
  constructor
  · rintro ⟨φ, hw, hg, inj, step⟩
    exact ⟨hg, φ, hw, inj, step⟩
  · rintro ⟨hg, φ, hw, inj, step⟩
    exact ⟨φ, hw, hg, inj, step⟩

/-- An exact outer substitution scales both components of the inner drift
by its side, even when the drift is not a multiple of the inner side. -/
theorem runsDrift_comp {A B C : Type}
    {F : Config A → Config A} {G : Config B → Config B} {H : Config C → Config C}
    {a b w g dx dy} (outer : Runs F G a b) (inner : RunsDrift G H w g dx dy) :
    RunsDrift F H (a * w) (b * g) (a * dx) (a * dy) := by
  obtain ⟨φ, ha, hb, inj, step⟩ := outer
  obtain ⟨hg, run⟩ := runs_sample.mp inner
  have lift : Runs (sample F (b * g) (a * dx) (a * dy)) (sample G g dx dy) a 1 := by
    refine ⟨φ, ha, by decide, inj, fun c => ?_⟩
    funext x y
    simp only [iter, sample, iter_scaled step, enc, Int.add_mul_ediv_left _ _ (Int.ne_of_gt ha),
      Int.add_mul_emod_self_left]
  exact runs_sample.mpr ⟨Nat.mul_pos hb hg, lift.trans run⟩

/-! Counting with the finite encodings of the radius reduction. A source
code must use every index. An upper bound on the destination suffices. -/

private def Full {X : Type} (a : Coded X) : Prop := ∀ i, a.enc (a.dec i) = i

private theorem full_prod {X Y : Type} {a : Coded X} {b : Coded Y}
    (ha : Full a) (hb : Full b) : Full (a.prod b) := by
  intro i
  apply Fin.ext
  unfold Full at ha hb
  simp only [Coded.prod, ha, hb, Nat.mod_add_div]

private theorem full_vector {X : Type} {a : Coded X} (ha : Full a) (n : Nat) :
    Full (a.vector n) := by
  induction n with
  | zero =>
    intro i
    have bound : i.val < 1 := i.isLt
    apply Fin.ext
    change 0 = i.val
    omega
  | succ n ih =>
    intro i
    let b := (a.vector n).prod a
    change b.enc ((fun j : Fin n => Fin.cases (b.dec i).2 (b.dec i).1 j.succ),
      Fin.cases (b.dec i).2 (b.dec i).1 0) = i
    simp only [Fin.cases_zero, Fin.cases_succ]
    exact full_prod ih ha i

private theorem count {X Y : Type} {a : Coded X} (ha : Full a) (b : Coded Y)
    (f : X → Y) (inj : Function.Injective f) : a.m ≤ b.m := by
  let g := fun i => b.enc (f (a.dec i))
  have one : Function.Injective g := by
    intro i j e
    have eq := inj (by simpa only [g, b.dec_enc] using congrArg b.dec e)
    unfold Full at ha
    simpa only [ha] using congrArg a.enc eq
  have nodup : ((List.finRange a.m).map g).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (one eq)) (List.nodup_finRange _))
  have subset : (List.finRange a.m).map g ⊆ List.finRange b.m := fun _ _ => List.mem_finRange _
  simpa only [List.length_map, List.length_finRange] using nodup.length_le_of_subset subset

private def tables (m q : Nat) : Coded (Table m q) :=
  (((((Coded.fin q).vector m).vector m).vector m).vector m).vector m

private theorem tables_full (m q : Nat) : Full (tables m q) := by
  unfold tables
  repeat apply full_vector
  exact fun _ => rfl

private theorem tables_size (m q : Nat) : (tables m q).m = q ^ (m^5) := by
  simp only [tables, Coded.vector_size, Coded.fin, ← Nat.pow_mul, Nat.pow_succ,
    Nat.pow_zero, Nat.one_mul]

private abbrev Picture (b q : Nat) := Fin b × (Fin q → Fin b → Fin b → Bool)

private def pictures (b q : Nat) : Coded (Picture b q) :=
  let bit : Coded Bool := ⟨2, fun v => ⟨v.toNat, by cases v <;> decide⟩,
    fun i => i.val == 1, fun v => by cases v <;> rfl⟩
  (Coded.fin b).prod (((bit.vector b).vector b).vector q)

private theorem pictures_size (b q : Nat) : (pictures b q).m = b * 2^(q*b^2) := by
  simp only [pictures, Coded.prod, Coded.fin, Coded.vector_size, ← Nat.pow_mul, Nat.pow_two,
    Nat.mul_comm (b*b) q]

/-! Neither delay nor drift is stored in the picture. For counting, record the
side minus one and pad the first two blocks to the common upper bound. -/

variable {q : Nat} {F : Automaton Bool} {f f' : Table q q}

private def shift (dx dy : Int) (c : Config Bool) : Config Bool :=
  fun x y => c (x+dx) (y+dy)

private theorem iter_shift (F : Automaton Bool) (g : Nat) (dx dy : Int) (c : Config Bool) :
    iter F.step g (shift dx dy c) = shift dx dy (iter F.step g c) := by
  induction g generalizing c with
  | zero => rfl
  | succ g ih =>
    have move : F.step (shift dx dy c) = shift dx dy (F.step c) := by
      funext x y
      simp only [Automaton.step, shift, Int.add_right_comm x dx, Int.add_right_comm y dy]
    rw [iter, iter, move, ih]

private structure Model (F : Automaton Bool) (f : Table q q) where
  side : Nat
  delay : Nat
  dx : Int
  dy : Int
  code : Fin q → Config Bool
  positive : 0 < side
  wait : 0 < delay
  inj : BlockInjective side code
  reset : ∀ c, shift dx dy (iter F.step delay (enc side code c)) = enc side code ((VN f).step c)

/-- The corrected host maps include the respective translations. -/
private def Model.update (m : Model F f) (c : Config Bool) : Config Bool :=
  shift m.dx m.dy (iter F.step m.delay c)

private theorem update_commute (m : Model F f) (n : Model F f') (c : Config Bool) :
    n.update (m.update c) = m.update (n.update c) := by
  unfold Model.update
  rw [iter_shift, iter_shift, ← iter_add, ← iter_add, Nat.add_comm m.delay]
  funext x y
  simp only [shift, Int.add_right_comm x m.dx n.dx, Int.add_right_comm y m.dy n.dy]

private def Model.picture (m : Model F f) (hq : 4 ≤ q) {b : Nat} (bound : m.side ≤ b) :
    Picture b 2 :=
  (⟨m.side - 1, by have := m.positive; omega⟩,
    fun s i j => if i.val < m.side ∧ j.val < m.side then m.code ⟨s.val,by omega⟩ i.val j.val else false)

private theorem decode {S T : Type} {w : Int} {φ : T → Config S}
    (hw : 0 < w) (inj : BlockInjective w φ) : Function.Injective (enc w φ) := by
  intro a b h
  funext x y
  apply inj
  intro i j hi hi' hj hj'
  have pixel := congrFun (congrFun h (i+w*x)) (j+w*y)
  simpa only [enc, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hw), Int.add_mul_emod_self_left,
    Int.ediv_eq_zero_of_lt hi hi', Int.ediv_eq_zero_of_lt hj hj', Int.zero_add,
    Int.emod_eq_of_lt hi hi', Int.emod_eq_of_lt hj hj'] using pixel

/-- Exact reset and injectivity transfer commutation to the targets
whenever their encoding maps agree. -/
private theorem commute (m : Model F f) (n : Model F f')
    (e : enc m.side m.code = enc n.side n.code) (c : Config (Fin q)) :
    (VN f').step ((VN f).step c) = (VN f).step ((VN f').step c) := by
  have other : ∀ c, n.update (enc m.side m.code c) = enc m.side m.code ((VN f').step c) := by
    rw [e]
    exact n.reset
  apply decode (by have := m.positive; omega) m.inj
  have reset : ∀ c, m.update (enc m.side m.code c) = enc m.side m.code ((VN f).step c) := m.reset
  rw [← other, ← reset c, ← reset, ← other c, update_commute]

/-! On ordinary symbols reserve the uniform crosses for a chain visiting
every symbol. Two more entries transmit a change from either neighbour.
Symbol q−2 is a marker and q−1 is the command to hold the centre. -/

private def ordinary (hq : 4 ≤ q) (a : Table (q-2) q) (o w e u d : Fin (q-2)) : Fin q :=
  let z : Fin (q-2) := ⟨0,by omega⟩
  let i : Fin (q-2) := ⟨1,by omega⟩
  if w = o ∧ e = o ∧ u = o ∧ d = o then ⟨o.val+1,by omega⟩
  else if o = z ∧ w = i ∧ e = z ∧ u = z ∧ d = z then ⟨0,by omega⟩
  else if o = z ∧ w = z ∧ e = i ∧ u = z ∧ d = z then ⟨0,by omega⟩
  else a o w e u d

private def rule (hq : 4 ≤ q) (a : Table (q-2) q) (o w e u d : Fin q) : Fin q :=
  if w.val = q-2 then ⟨q-1,by omega⟩
  else if z : o.val < q-2 ∧ w.val < q-2 ∧ e.val < q-2 ∧ u.val < q-2 ∧ d.val < q-2 then
    ordinary hq a ⟨o.val,z.1⟩ ⟨w.val,z.2.1⟩ ⟨e.val,z.2.2.1⟩ ⟨u.val,z.2.2.2.1⟩ ⟨d.val,z.2.2.2.2⟩
  else o

private def flat (s : Fin q) : Config (Fin q) := fun _ _ => s

private theorem advance (hq : 4 ≤ q) (a : Table (q-2) q) (i : Nat) (hi : i+1 < q) :
    (VN (rule hq a)).step (flat ⟨i,by omega⟩) = flat ⟨i+1,hi⟩ := by
  funext x y
  rw [VN_step, rule]
  unfold flat
  by_cases last : i = q-2
  · rw [ite_eq_left last]
    exact Fin.ext (show q-1 = i+1 by omega)
  · have small : i < q-2 := by omega
    rw [ite_eq_right last, dite_eq_left ⟨small,small,small,small,small⟩]
    simp [ordinary]

/-- If the first two uniform encodings coincide, the commuting host
maps agree on the entire chain, even with unrelated delays and drift. -/
private theorem same_code (hq : 4 ≤ q) {a a' : Table (q-2) q}
    (m : Model F (rule hq a)) (n : Model F (rule hq a')) {b : Nat}
    {hm : m.side ≤ b} {hn : n.side ≤ b} (e : m.picture hq hm = n.picture hq hn) :
    enc m.side m.code = enc n.side n.code := by
  have w : m.side = n.side := by
    have eq : m.side - 1 = n.side - 1 := congrArg (fun p => p.1.val) e
    have := m.positive
    have := n.positive
    omega
  let X := fun s => enc m.side m.code (flat s)
  let Y := fun s => enc n.side n.code (flat s)
  have base (s : Fin q) (hs : s.val < 2) : X s = Y s := by
    have pos : 0 < (m.side : Int) := by have := m.positive; omega
    funext x y
    let i := x % (m.side : Int)
    let j := y % (m.side : Int)
    have hi : 0 ≤ i := Int.emod_nonneg _ (by omega)
    have hj : 0 ≤ j := Int.emod_nonneg _ (by omega)
    have hi' : i < m.side := Int.emod_lt_of_pos _ pos
    have hj' : j < m.side := Int.emod_lt_of_pos _ pos
    have same := congrArg (fun p : Picture b 2 =>
      p.2 ⟨s.val,hs⟩ ⟨i.toNat,by omega⟩ ⟨j.toNat,by omega⟩) e
    have inside : i.toNat < m.side ∧ j.toNat < m.side := by omega
    simp only [X,Y,enc,flat,← w]
    simpa only [Model.picture, ← w, ite_eq_left inside,
      Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj] using same
  have stepX (i : Nat) (hi : i+1 < q) :
      m.update (X ⟨i,by omega⟩) = X ⟨i+1,hi⟩ := by
    unfold Model.update X
    rw [m.reset, advance hq a i hi]
  have stepY (i : Nat) (hi : i+1 < q) :
      n.update (Y ⟨i,by omega⟩) = Y ⟨i+1,hi⟩ := by
    unfold Model.update Y
    rw [n.reset, advance hq a' i hi]
  -- Induct on equality both at the current uniform plane and after one update.
  have chain (i : Nat) (hi : i < q) :
      X ⟨i,hi⟩ = Y ⟨i,hi⟩ ∧ m.update (X ⟨i,hi⟩) = n.update (Y ⟨i,hi⟩) := by
    induction i with
    | zero =>
      refine ⟨base _ (by simp),?_⟩
      rw [stepX 0 (by omega),stepY 0 (by omega)]
      exact base _ (by simp)
    | succ i ih =>
      obtain ⟨same,next⟩ := ih (by omega)
      rw [← stepX i hi,← stepY i hi]
      refine ⟨next,?_⟩
      rw [next, update_commute n m, ← next, same]
  funext c x y
  have eq := (chain (c (x / m.side) (y / m.side)).val (Fin.isLt _)).1
  simpa only [X,Y,enc,flat,← w] using congrFun (congrFun eq x) y

/-- Remember exactly the q overwritten values alongside the picture. -/
private def reserved (hq : 4 ≤ q) (a : Table (q-2) q) :
    (Fin (q-2) → Fin q) × Fin q × Fin q :=
  let z : Fin (q-2) := ⟨0,by omega⟩
  let i : Fin (q-2) := ⟨1,by omega⟩
  (fun s => a s s s s s, a z i z z z, a z z i z z)

private theorem recover (hq : 4 ≤ q) {a a' : Table (q-2) q}
    (agree : reserved hq a = reserved hq a') (same : ordinary hq a = ordinary hq a') : a = a' := by
  funext o w e u d
  have read := congrArg (fun t : Table (q-2) q => t o w e u d) same
  simp only [ordinary] at read
  split at read
  · rename_i h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact congrFun (congrArg Prod.fst agree) _
  split at read
  · rename_i h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact congrArg (fun p => p.2.1) agree
  split at read
  · rename_i h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact congrArg (fun p => p.2.2) agree
  exact read

/-- A marker two places west makes the second step preserve the first
step's answer at the origin, regardless of the second table. -/
private theorem hold (hq : 4 ≤ q) (a a' : Table (q-2) q) (c : Config (Fin q))
    (west : (c (-2) 0).val = q-2) :
    (VN (rule hq a')).step ((VN (rule hq a)).step c) 0 0 = (VN (rule hq a)).step c 0 0 := by
  have pass : ((VN (rule hq a)).step c (-1) 0).val = q-1 := by
    rw [VN_step, rule, show (-1 : Int)-1 = -2 by decide, ite_eq_left west]
  rw [VN_step, Int.zero_sub, rule, ite_eq_right (by omega), dite_eq_right (by omega)]

private theorem distinguish (hq : 4 ≤ q) {a a' : Table (q-2) q}
    (agree : reserved hq a = reserved hq a')
    (comm : ∀ c, (VN (rule hq a')).step ((VN (rule hq a)).step c) =
      (VN (rule hq a)).step ((VN (rule hq a')).step c)) : a = a' := by
  apply recover hq agree
  funext o w e u d
  let lift := fun i : Fin (q-2) => (⟨i.val,by omega⟩ : Fin q)
  let c : Config (Fin q) := fun x y =>
    if x = -2 then ⟨q-2,by omega⟩ else if x = -1 then lift w else if x = 1 then lift e
    else if y = -1 then lift u else if y = 1 then lift d else lift o
  have west : (c (-2) 0).val = q-2 := by simp [c]
  have read (t : Table (q-2) q) : (VN (rule hq t)).step c 0 0 = ordinary hq t o w e u d := by
    rw [VN_step]
    change rule hq t (lift o) (lift w) (lift e) (lift u) (lift d) = _
    simp only [rule, lift, ite_eq_right (Nat.ne_of_lt w.isLt)]
    rw [dite_eq_left ⟨o.isLt,w.isLt,e.isLt,u.isLt,d.isLt⟩]
  have same := congrFun (congrFun (comm c) 0) 0
  rwa [hold hq a a' c west, hold hq a' a c west, read, read] at same

/-- Count just the side and two padded blocks. The q auxiliary symbols
recover the overwritten table entries, so their factor cancels. -/
private theorem budget (hq : 4 ≤ q) (b : Nat)
    (models : ∀ a, Model F (rule hq a)) (bound : ∀ a, (models a).side ≤ b) :
    q^((q-2)^5 - q) ≤ b * 2^(2*b^2) := by
  let encode := fun a => ((models a).picture hq (bound a), reserved hq a)
  have one : Function.Injective encode := by
    intro a a' eq
    exact distinguish hq (congrArg Prod.snd eq)
      (commute (models a) (models a')
        (same_code hq _ _ (hm := bound a) (hn := bound a') (congrArg Prod.fst eq)))
  let aux := ((Coded.fin q).vector (q-2)).prod ((Coded.fin q).prod (Coded.fin q))
  have h := count (tables_full (q-2) q) ((pictures b 2).prod aux) encode one
  simp only [aux,Coded.prod,pictures_size,tables_size,Coded.vector_size,Coded.fin,
    ← Nat.pow_two q,← Nat.pow_add q,show q-2+2 = q by omega] at h
  have enough : q ≤ (q-2)^5 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hq
    grind
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := q) (by omega : 0 < q))
  rwa [Nat.pow_sub_mul_pow q enough]

private theorem smallest {X : Type} (v : X → Nat) (x : X) : ∃ a, ∀ y, v a ≤ v y := by
  generalize h : v x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases better : ∃ y, v y < n
    · obtain ⟨y,hy⟩ := better
      exact ih _ hy y rfl
    · exact ⟨x,fun y => h ▸ Nat.le_of_not_gt (fun lt => better ⟨y,lt⟩)⟩

private theorem largest {X : Type} (a : Coded X) (x : X) (v : X → Nat) :
    ∃ b, ∀ y, v y ≤ v b := by
  let l := (List.finRange a.m).map (fun i => v (a.dec i))
  have member (y : X) : v y ∈ l :=
    List.mem_map.mpr ⟨a.enc y,List.mem_finRange _,by rw [a.dec_enc]⟩
  cases e : l.max? with
  | none => have := member x; rw [List.max?_eq_none_iff.mp e] at this; contradiction
  | some n =>
    obtain ⟨mem,hi⟩ := List.max?_eq_some_iff.mp e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨a.dec i,fun y => hi _ (member y)⟩

/-! The bound uses only the horizontal reach of the host. -/

private theorem cone {R : Nat} (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R) (g : Nat)
    (c d : Config Bool) (x y : Int)
    (same : ∀ i j : Int, x - ↑(R*g) ≤ i → i ≤ x + ↑(R*g) → c i j = d i j) :
    iter F.step g c x y = iter F.step g d x y := by
  induction g generalizing x y with
  | zero => exact same x y (by omega) (by omega)
  | succ g ih =>
    rw [iter_add F.step g 1, iter_add F.step g 1]
    change F.rule _ = F.rule _
    apply congrArg F.rule
    funext k
    apply ih
    intro i j lo hi
    have := radius _ (List.get_mem F.nbhd k)
    apply same <;> rw [Nat.mul_succ] <;> omega

/-- Change the column opposite the drift. Either reserved cross
changes the output at the origin from 1 to 0. If the cone
is too short, agreement on the first k columns counted from the edge
opposite the change forces agreement on the next column as well. -/
private theorem speed (hq : 4 ≤ q) {a : Table (q-2) q} (m : Model F (rule hq a))
    {R : Nat} (radius : ∀ p ∈ F.nbhd, p.1.natAbs ≤ R) : m.side + m.dx.natAbs ≤ R*m.delay := by
  apply Nat.le_of_not_gt
  intro slow
  let z : Fin q := ⟨0,by omega⟩
  let o : Fin q := ⟨1,by omega⟩
  let c : Config (Fin q) := fun _ _ => z
  let col : Int := if 0 ≤ m.dx then -1 else 1
  let d : Config (Fin q) := fun x _ => if x = col then o else z
  have hc : (VN (rule hq a)).step c 0 0 = o :=
    congrFun (congrFun (advance hq a 0 (by omega)) 0) 0
  have hd : (VN (rule hq a)).step d 0 0 = z := by
    rw [VN_step]
    by_cases h : 0 ≤ m.dx <;>
      simp [d,col,h,z,o,rule,ordinary,Fin.ext_iff,show 0 < q-2 by omega,show 1 < q-2 by omega,
        show 0 ≠ q-2 by omega,show 1 ≠ q-2 by omega]
  have pos : 0 < (m.side : Int) := by have := m.positive; omega
  let rank := fun i : Int => if 0 ≤ m.dx then (m.side : Int)-1-i else i
  have agree (k : Nat) : ∀ i j : Int, 0 ≤ i → i < m.side → rank i < k → 0 ≤ j → j < m.side →
      m.code z i j = m.code o i j := by
    induction k with
    | zero => intros; unfold rank at *; split at * <;> omega
    | succ k ih =>
      intro i j hi hi' before hj hj'
      have atOutput := cone radius m.delay (enc m.side m.code c) (enc m.side m.code d)
          (i+m.dx) (j+m.dy) (by
        intro x y left right
        simp only [enc,c,d]
        by_cases changed : x / (m.side : Int) = col
        · rw [ite_eq_left changed]
          have repr := Int.emod_add_mul_ediv x (m.side : Int)
          rw [changed] at repr
          refine ih _ _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ pos) ?_
            (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ pos)
          by_cases h : 0 ≤ m.dx <;>
            simp only [rank,col,h,ite_true,ite_false,Int.mul_one,Int.mul_neg_one] at before repr ⊢ <;>
            omega
        · rw [ite_eq_right changed])
      have reset (v : Config (Fin q)) :=
        congrFun (congrFun (m.reset v) i) j
      unfold shift at reset
      rw [reset, reset] at atOutput
      simpa only [enc, Int.ediv_eq_zero_of_lt hi hi', Int.ediv_eq_zero_of_lt hj hj',
        Int.emod_eq_of_lt hi hi', Int.emod_eq_of_lt hj hj', hc, hd] using atOutput.symm
  have same := m.inj z o (fun i j hi hi' => agree m.side i j hi hi' (by unfold rank; split <;> omega))
  exact Nat.zero_ne_one (congrArg Fin.val same)

private theorem model_of_run {w dx dy : Int} {g : Nat}
    (h : RunsDrift F.step (VN f).step w g dx dy) :
    ∃ m : Model F f, (m.side : Int) = w ∧ m.delay = g ∧ m.dx = dx ∧ m.dy = dy := by
  obtain ⟨φ, pos, wait, inj, reset⟩ := h
  have cast : (w.toNat : Int) = w := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨w.toNat,g,dx,dy,φ,by omega,wait,by rwa [cast],?_⟩, cast, rfl, rfl, rfl⟩
  rw [cast]
  exact fun c => funext fun x => funext (reset c x)

/-- Minimise over the allowed translations. This way the witness attaining
the bound obeys the same translation convention as the hypothesis. -/
private theorem hard (F : Automaton Bool) {q : Nat} (hq : 4 ≤ q) (ok : Int → Int → Prop)
    (all : ∀ f : Table q q, ∃ w g dx dy, ok dx dy ∧ RunsDrift F.step (VN f).step w g dx dy) :
    ∃ (f : Table q q) (b t : Nat) (x y : Int), ok x y ∧ RunsDrift F.step (VN f).step b t x y ∧
      q^((q-2)^5 - q) ≤ b * 2^(2*b^2) ∧
      ∀ (w : Int) (g : Nat) (dx dy : Int), ok dx dy → RunsDrift F.step (VN f).step w g dx dy →
        (b : Int) ≤ w ∧ ∀ R : Nat, (∀ p ∈ F.nbhd, p.1.natAbs ≤ R) → w + ↑dx.natAbs ≤ ↑(R*g) := by
  let Allowed := fun a : Table (q-2) q => {m : Model F (rule hq a) // ok m.dx m.dy}
  have least (a : Table (q-2) q) : ∃ m : Allowed a, ∀ k : Allowed a, m.val.side ≤ k.val.side := by
    obtain ⟨_,_,_,_,yes,run⟩ := all (rule hq a)
    obtain ⟨m,_,_,rfl,rfl⟩ := model_of_run run
    exact smallest (fun k : Allowed a => k.val.side) ⟨m,yes⟩
  obtain ⟨best,minimal⟩ := Classical.axiomOfChoice least
  let models := fun a => (best a).val
  let seed : Table (q-2) q := fun _ _ _ _ _ => ⟨0,by omega⟩
  obtain ⟨a,upper⟩ := largest (tables (q-2) q) seed (fun x => (models x).side)
  let m := models a
  refine ⟨rule hq a, m.side, m.delay, m.dx, m.dy, (best a).property,
    ⟨m.code, by have := m.positive; omega, m.wait, m.inj,
      fun c x y => congrFun (congrFun (m.reset c) x) y⟩, budget hq _ models upper, ?_⟩
  intro w g dx dy yes run
  obtain ⟨k,rfl,rfl,rfl,rfl⟩ := model_of_run run
  have lo : m.side ≤ k.side := minimal a ⟨k,yes⟩
  exact ⟨by omega,fun _ radius => by have := speed hq k radius; omega⟩

/-- A fixed translation of the output per round costs no extra entries in
the counting argument. Horizontal displacement adds to the required reach. -/
theorem hard_target_drift_sharp (F : Automaton Bool) {q : Nat} (hq : 4 ≤ q)
    (all : ∀ f : Table q q, ∃ w g dx dy, RunsDrift F.step (VN f).step w g dx dy) :
    ∃ (f : Table q q) (b t : Nat) (x y : Int), RunsDrift F.step (VN f).step b t x y ∧
      q^((q-2)^5 - q) ≤ b * 2^(2*b^2) ∧
      ∀ (w : Int) (g : Nat) (dx dy : Int), RunsDrift F.step (VN f).step w g dx dy →
        (b : Int) ≤ w ∧ ∀ R : Nat, (∀ p ∈ F.nbhd, p.1.natAbs ≤ R) → w + ↑dx.natAbs ≤ ↑(R*g) := by
  simpa only [true_and,true_implies] using
    hard F hq (fun _ _ => True) (by simpa only [true_and] using all)

/-- For every binary host simulating all labelled q-state cross rules,
one such target simultaneously forces a large block side and a long
simulation time. Its minimum side b is attained. Both bounds apply
to every simulation of this target, without any cap on the delay. -/
theorem hard_target_sharp (F : Automaton Bool) {q : Nat} (hq : 4 ≤ q)
    (all : ∀ f : Table q q, Simulates F (VN f)) :
    ∃ (f : Table q q) (b t : Nat), Runs F.step (VN f).step b t ∧
      q^((q-2)^5 - q) ≤ b * 2^(2*b^2) ∧
      ∀ (w : Int) (g : Nat), Runs F.step (VN f).step w g →
        (b : Int) ≤ w ∧ ∀ R : Nat, (∀ p ∈ F.nbhd, p.1.natAbs ≤ R) → w ≤ ↑(R*g) := by
  obtain ⟨f,b,t,_,_,⟨rfl,rfl⟩,run,count,lower⟩ := hard F hq (fun x y => x = 0 ∧ y = 0) (by
    intro f
    obtain ⟨w,g,h⟩ := all f
    exact ⟨w,g,0,0,⟨rfl,rfl⟩,runsDrift_zero.mpr h⟩)
  refine ⟨f,b,t,runsDrift_zero.mp run,count,fun w g sim => ?_⟩
  simpa only [Int.natAbs_zero,Int.natCast_zero,Int.add_zero] using
    lower w g 0 0 ⟨rfl,rfl⟩ (runsDrift_zero.mpr sim)

/-! The earlier count charging all q blocks follows by weakening the new
one. For q > 32 a second copy of the two-block count more than covers the
q overwritten entries. -/

private theorem all_blocks {q b : Nat} (hq : 4 ≤ q)
    (h : q^((q-2)^5 - q) ≤ b * 2^(2*b^2)) :
    q^((q-2)^5 - 32) ≤ b * 2^(q*b^2) := by
  by_cases small : q ≤ 32
  · exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left small _))
      (Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (by omega)))))
  have room : (q-2)^5 - 32 ≤ ((q-2)^5 - q)*2 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hq
    grind
  have side : b ≤ 2^(b^2) :=
    Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) b) (Nat.le_of_lt Nat.lt_two_pow_self)
  calc
    q^((q-2)^5 - 32) ≤ q^(((q-2)^5 - q)*2) := Nat.pow_le_pow_right (by omega) room
    _ = (q^((q-2)^5 - q))^2 := Nat.pow_mul ..
    _ ≤ (b * 2^(2*b^2))^2 := Nat.pow_le_pow_left h 2
    _ = b * (b * 2^(4*b^2)) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_two b, Nat.mul_assoc]
      congr 3
      omega
    _ ≤ b * (2^(b^2) * 2^(4*b^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ side)
    _ ≤ b * 2^(q*b^2) := by
      rw [← Nat.pow_add, Nat.add_comm, ← Nat.succ_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (by omega)))

theorem hard_target_drift (F : Automaton Bool) {q : Nat} (hq : 4 ≤ q)
    (all : ∀ f : Table q q, ∃ w g dx dy, RunsDrift F.step (VN f).step w g dx dy) :
    ∃ (f : Table q q) (b t : Nat) (x y : Int), RunsDrift F.step (VN f).step b t x y ∧
      q^((q-2)^5 - 32) ≤ b * 2^(q*b^2) ∧
      ∀ (w : Int) (g : Nat) (dx dy : Int), RunsDrift F.step (VN f).step w g dx dy →
        (b : Int) ≤ w ∧ ∀ R : Nat, (∀ p ∈ F.nbhd, p.1.natAbs ≤ R) → w + ↑dx.natAbs ≤ ↑(R*g) := by
  obtain ⟨f,b,t,x,y,run,h,lo⟩ := hard_target_drift_sharp F hq all
  exact ⟨f,b,t,x,y,run,all_blocks hq h,lo⟩

theorem hard_target (F : Automaton Bool) {q : Nat} (hq : 4 ≤ q)
    (all : ∀ f : Table q q, Simulates F (VN f)) :
    ∃ (f : Table q q) (b t : Nat), Runs F.step (VN f).step b t ∧
      q^((q-2)^5 - 32) ≤ b * 2^(q*b^2) ∧
      ∀ (w : Int) (g : Nat), Runs F.step (VN f).step w g →
        (b : Int) ≤ w ∧ ∀ R : Nat, (∀ p ∈ F.nbhd, p.1.natAbs ≤ R) → w ≤ ↑(R*g) := by
  obtain ⟨f,b,t,run,h,lo⟩ := hard_target_sharp F hq all
  exact ⟨f,b,t,run,all_blocks hq h,lo⟩

#print axioms hard_target_sharp
#print axioms hard_target_drift_sharp
#print axioms hard_target
#print axioms hard_target_drift

end CA.BlockLower
