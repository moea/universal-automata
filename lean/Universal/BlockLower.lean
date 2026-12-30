import Universal.Radius

/-! Lower bounds for exact simulation of one step of a labelled cross rule.
The same block table can be reused at different delays and translations only
for commuting targets. Two markers force noncommutation. A binary subrule
forces propagation in both horizontal directions. -/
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
side minus one and pad every symbol block to the common upper bound. -/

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

private def Model.picture (a : Model F f) {b : Nat} (bound : a.side ≤ b) : Picture b q :=
  (⟨a.side - 1, by have := a.positive; omega⟩, fun s i j => a.code s i.val j.val)

private theorem same_code (a : Model F f) (a' : Model F f') {b : Nat}
    {ha : a.side ≤ b} {ha' : a'.side ≤ b} (e : a.picture ha = a'.picture ha') :
    enc a.side a.code = enc a'.side a'.code := by
  have w : a.side = a'.side := by
    have eq : a.side - 1 = a'.side - 1 := congrArg (fun p => p.1.val) e
    have := a.positive
    have := a'.positive
    omega
  have pixel (s : Fin q) (i j : Int) (hi : 0 ≤ i) (hi' : i < b) (hj : 0 ≤ j) (hj' : j < b) :
      a.code s i j = a'.code s i j := by
    have same := congrArg (fun p : Picture b q =>
      p.2 s ⟨i.toNat,by omega⟩ ⟨j.toNat,by omega⟩) e
    simpa only [Model.picture, Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj] using same
  have pos : 0 < (a.side : Int) := by have := a.positive; omega
  funext c x y
  simp only [enc, ← w]
  apply pixel
  · exact Int.emod_nonneg _ (by omega)
  · have := Int.emod_lt_of_pos x pos; omega
  · exact Int.emod_nonneg _ (by omega)
  · have := Int.emod_lt_of_pos y pos; omega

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

/-- Powers of the host and translations commute. Exact reset and injectivity
transfer commutation to the targets whenever they use the same block table. -/
private theorem commute (a : Model F f) (a' : Model F f') {b : Nat}
    {ha : a.side ≤ b} {ha' : a'.side ≤ b} (e : a.picture ha = a'.picture ha') (c : Config (Fin q)) :
    (VN f').step ((VN f).step c) = (VN f).step ((VN f').step c) := by
  have other := a'.reset
  rw [← same_code a a' e] at other
  apply decode (by have := a.positive; omega) a.inj
  rw [← other, ← a.reset c, ← a.reset, ← other c, iter_shift, iter_shift,
    ← iter_add, ← iter_add, Nat.add_comm a.delay]
  funext x y
  simp only [shift, Int.add_right_comm x a.dx a'.dx, Int.add_right_comm y a.dy a'.dy]

/-! On ordinary symbols an entire table is free except for the 32 binary
crosses. Reserve q−2 as a marker and q−1 as the command to hold the centre. -/

private def rule (hq : 4 ≤ q) (a : Table (q-2) q) (o w e u d : Fin q) : Fin q :=
  if w.val = q-2 then ⟨q-1,by omega⟩
  else if z : o.val < q-2 ∧ w.val < q-2 ∧ e.val < q-2 ∧ u.val < q-2 ∧ d.val < q-2 then
    if o.val < 2 ∧ w.val < 2 ∧ e.val < 2 ∧ u.val < 2 ∧ d.val < 2 then
      if w.val = 1 then w else e
    else a ⟨o.val,z.1⟩ ⟨w.val,z.2.1⟩ ⟨e.val,z.2.2.1⟩ ⟨u.val,z.2.2.2.1⟩ ⟨d.val,z.2.2.2.2⟩
  else o

private def binary (hq : 4 ≤ q) (a : Table (q-2) q) : Table 2 q :=
  let lift := fun i : Fin 2 => (⟨i.val,by omega⟩ : Fin (q-2))
  fun o w e u d => a (lift o) (lift w) (lift e) (lift u) (lift d)

/-- A marker two places west makes the second step preserve the first
step's answer at the origin, regardless of the second table. -/
private theorem hold (hq : 4 ≤ q) (a a' : Table (q-2) q) (c : Config (Fin q))
    (west : (c (-2) 0).val = q-2) :
    (VN (rule hq a')).step ((VN (rule hq a)).step c) 0 0 = (VN (rule hq a)).step c 0 0 := by
  have pass : ((VN (rule hq a)).step c (-1) 0).val = q-1 := by
    rw [VN_step, rule, show (-1 : Int)-1 = -2 by decide, ite_eq_left west]
  rw [VN_step, Int.zero_sub, rule, ite_eq_right (by omega), dite_eq_right (by omega)]

private theorem distinguish (hq : 4 ≤ q) {a a' : Table (q-2) q}
    (agree : binary hq a = binary hq a')
    (comm : ∀ c, (VN (rule hq a')).step ((VN (rule hq a)).step c) =
      (VN (rule hq a)).step ((VN (rule hq a')).step c)) : a = a' := by
  funext o w e u d
  by_cases bits : o.val < 2 ∧ w.val < 2 ∧ e.val < 2 ∧ u.val < 2 ∧ d.val < 2
  · exact congrArg (fun t : Table 2 q =>
      t ⟨o.val,bits.1⟩ ⟨w.val,bits.2.1⟩ ⟨e.val,bits.2.2.1⟩
        ⟨u.val,bits.2.2.2.1⟩ ⟨d.val,bits.2.2.2.2⟩) agree
  let lift := fun i : Fin (q-2) => (⟨i.val,by omega⟩ : Fin q)
  let c : Config (Fin q) := fun x y =>
    if x = -2 then ⟨q-2,by omega⟩ else if x = -1 then lift w else if x = 1 then lift e
    else if y = -1 then lift u else if y = 1 then lift d else lift o
  have west : (c (-2) 0).val = q-2 := by simp [c]
  have read (t : Table (q-2) q) : (VN (rule hq t)).step c 0 0 = t o w e u d := by
    rw [VN_step]
    change rule hq t (lift o) (lift w) (lift e) (lift u) (lift d) = _
    simp only [rule, lift, ite_eq_right (Nat.ne_of_lt w.isLt), ite_eq_right bits]
    rw [dite_eq_left ⟨o.isLt,w.isLt,e.isLt,u.isLt,d.isLt⟩]
  have same := congrFun (congrFun (comm c) 0) 0
  rwa [hold hq a a' c west, hold hq a' a c west, read, read] at same

/-- Remember the 32 overwritten values alongside the picture. The pair
determines the entire ordinary table, so their factor cancels. -/
private theorem budget (hq : 4 ≤ q) (b : Nat)
    (models : ∀ a, Model F (rule hq a)) (bound : ∀ a, (models a).side ≤ b) :
    q^((q-2)^5 - 32) ≤ b * 2^(q*b^2) := by
  let encode := fun a => ((models a).picture (bound a), binary hq a)
  have one : Function.Injective encode := by
    intro a a' eq
    exact distinguish hq (congrArg Prod.snd eq)
      (commute (models a) (models a') (ha := bound a) (ha' := bound a') (congrArg Prod.fst eq))
  have h := count (tables_full (q-2) q) ((pictures b q).prod (tables 2 q)) encode one
  simp only [Coded.prod, pictures_size, tables_size, show 2^5 = 32 by decide] at h
  have enough : 32 ≤ (q-2)^5 := Nat.pow_le_pow_left (by omega : 2 ≤ q-2) 5
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 32) (by omega : 0 < q))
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

private theorem binary_or (hq : 4 ≤ q) (a : Table (q-2) q) (c : Config (Fin q))
    (small : ∀ x y, (c x y).val < 2) :
    (VN (rule hq a)).step c 0 0 = if (c (-1) 0).val = 1 then c (-1) 0 else c 1 0 := by
  have low (x y : Int) : (c x y).val < q-2 := by have := small x y; omega
  rw [VN_step, rule, ite_eq_right (Nat.ne_of_lt (low _ _)),
    dite_eq_left ⟨low _ _,low _ _,low _ _,low _ _,low _ _⟩,
    ite_eq_left ⟨small _ _,small _ _,small _ _,small _ _,small _ _⟩]
  rfl

/-- Change the column opposite the drift. Binary OR transmits the change
from either side, so only one binary subalphabet is needed. If the cone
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
  have hc : (VN (rule hq a)).step c 0 0 = z := by
    rw [binary_or hq a c (by intros; simp [c,z])]
    rfl
  have hd : (VN (rule hq a)).step d 0 0 = o := by
    rw [binary_or hq a d (by intro x y; unfold d; split <;> simp [z,o])]
    by_cases h : 0 ≤ m.dx <;> simp [d,col,h,z,o]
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
        Int.emod_eq_of_lt hi hi', Int.emod_eq_of_lt hj hj', hc, hd] using atOutput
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
      q^((q-2)^5 - 32) ≤ b * 2^(q*b^2) ∧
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
theorem hard_target_drift (F : Automaton Bool) {q : Nat} (hq : 4 ≤ q)
    (all : ∀ f : Table q q, ∃ w g dx dy, RunsDrift F.step (VN f).step w g dx dy) :
    ∃ (f : Table q q) (b t : Nat) (x y : Int), RunsDrift F.step (VN f).step b t x y ∧
      q^((q-2)^5 - 32) ≤ b * 2^(q*b^2) ∧
      ∀ (w : Int) (g : Nat) (dx dy : Int), RunsDrift F.step (VN f).step w g dx dy →
        (b : Int) ≤ w ∧ ∀ R : Nat, (∀ p ∈ F.nbhd, p.1.natAbs ≤ R) → w + ↑dx.natAbs ≤ ↑(R*g) := by
  simpa only [true_and,true_implies] using
    hard F hq (fun _ _ => True) (by simpa only [true_and] using all)

/-- For every binary host simulating all labelled q-state cross rules,
one such target simultaneously forces a large block side and a long
simulation time. Its minimum side b is attained. Both bounds apply
to every simulation of this target, without any cap on the delay. -/
theorem hard_target (F : Automaton Bool) {q : Nat} (hq : 4 ≤ q)
    (all : ∀ f : Table q q, Simulates F (VN f)) :
    ∃ (f : Table q q) (b t : Nat), Runs F.step (VN f).step b t ∧
      q^((q-2)^5 - 32) ≤ b * 2^(q*b^2) ∧
      ∀ (w : Int) (g : Nat), Runs F.step (VN f).step w g →
        (b : Int) ≤ w ∧ ∀ R : Nat, (∀ p ∈ F.nbhd, p.1.natAbs ≤ R) → w ≤ ↑(R*g) := by
  obtain ⟨f,b,t,_,_,⟨rfl,rfl⟩,run,count,lower⟩ := hard F hq (fun x y => x = 0 ∧ y = 0) (by
    intro f
    obtain ⟨w,g,h⟩ := all f
    exact ⟨w,g,0,0,⟨rfl,rfl⟩,runsDrift_zero.mpr h⟩)
  refine ⟨f,b,t,runsDrift_zero.mp run,count,fun w g sim => ?_⟩
  simpa only [Int.natAbs_zero,Int.natCast_zero,Int.add_zero] using
    lower w g 0 0 ⟨rfl,rfl⟩ (runsDrift_zero.mpr sim)

#print axioms hard_target
#print axioms hard_target_drift

end CA.BlockLower
