import Universal.Crossing
import Universal.Tiles

/-! The one-signal restriction V of U. Sections 6 and 7.
The first argument handles arbitrary targets by giving every configuration a
predecessor. The second preserves the exact costs of the two-wave compiler. -/
namespace CA.SmallStreet

abbrev U := Street Planar.out
abbrev Cell := Bool → Bool → Planar × Bool

/-- The second output always carries the signal. Only a gate also emits
it on the main output. The main direction is horizontal on the diagonal. -/
def expand (s : Cell) : Quad Planar := fun i j =>
  let (k,b) := s i j
  match k with
  | .gate => ⟨.gate,b,b⟩
  | .pass => if i == j then ⟨.pass,false,b⟩ else ⟨.pass,b,false⟩

def pack (q : Quad Planar) : Cell := fun i j =>
  ((q i j).kind, if i == j then (q i j).v else (q i j).h)

theorem leftInverse (s : Cell) : pack (expand s) = s := by
  funext i j
  unfold pack expand
  generalize s i j = p
  obtain ⟨k,b⟩ := p
  cases i <;> cases j <;> cases k <;> rfl

/-- A von Neumann rule with 4^4 states. -/
def small : Automaton Cell :=
  ⟨U.nbhd, fun w => pack (U.rule (fun i => expand (w i)))⟩

def lift (c : Config Cell) : Config (Quad Planar) := fun x y => expand (c x y)
def project (c : Config (Quad Planar)) : Config Cell := fun x y => pack (c x y)

theorem image (c : Config (Quad Planar)) : lift (project (U.step c)) = U.step c := by
  funext x y i j
  cases i <;> cases j <;>
    simp only [lift, project, pack, expand, U, Street, Automaton.step, quadRule,
      tileOut, List.get, ite_true, Bool.false_eq_true, ite_false, Int.add_zero] <;>
    split <;> simp_all [Planar.out]

theorem lift_step (c : Config Cell) : lift (small.step c) = U.step (lift c) :=
  image (lift c)

theorem restriction : Simulates U small := by
  apply Sim.cellwise expand _ 1 (by decide)
  · intro c
    exact (lift_step c).symm
  · intro s t e
    rw [← leftInverse s, e, leftInverse]

theorem lift_iter (c : Config Cell) (g : Nat) :
    lift (iter small.step g c) = iter U.step g (lift c) := by
  induction g generalizing c with
  | zero => rfl
  | succ g ih => rw [iter, ih, lift_step]; rfl

/-- Attach a fresh copy of each state. A fresh centre loads its ordinary
counterpart. Once all states are ordinary, the original dynamics apply. -/
def double {n : Nat} (A : Automaton (Fin n)) : Automaton (Fin (n+n)) :=
  ⟨(0,0) :: A.nbhd, fun w =>
    let a := (Coded.fin n).sum (Coded.fin n)
    let get := fun i => Sum.elim id id (a.dec (w i))
    a.enc (.inl (match a.dec (w ⟨0, by simp⟩) with
      | .inl _ => A.rule fun i => get i.succ
      | .inr s => s))⟩

def tag {n : Nat} (fresh : Bool) (s : Fin n) : Fin (n+n) :=
  ((Coded.fin n).sum (Coded.fin n)).enc (if fresh then .inr s else .inl s)

theorem load_step {n : Nat} (A : Automaton (Fin n)) (c : Config (Fin n)) (b : Bool) :
    (double A).step (fun x y => tag b (c x y)) =
    fun x y => tag false (if b then c x y else A.step c x y) := by
  funext x y
  cases b <;> simp only [Automaton.step, double, tag, List.get,
    Int.add_zero, Bool.false_eq_true, ite_true, ite_false, Coded.dec_enc] <;> rfl

theorem small_universal : IntrinsicallyUniversal small := by
  intro n A
  obtain ⟨w,g,f,hw,hg,inj,run⟩ := planar_universal _ (double A)
  let code := fun (s : Fin n) i j => pack (f (tag false s) i j)
  have good (c : Config (Fin n)) :
      lift (enc w code c) = enc w f (fun x y => tag false (c x y)) := by
    change lift (project (enc w f (fun x y => tag false (c x y)))) = _
    have init := run (fun x y => tag true (c x y))
    rw [load_step A c true] at init
    simp only [ite_true] at init
    rw [← init, show g = (g-1)+1 by omega, iter_add]
    exact image _
  refine ⟨w,g,code,hw,hg,?_,?_⟩
  · intro s t h
    have eq : tag false s = tag false t := by
      apply inj
      intro i j hi hi' hj hj'
      have e (z : Fin n) := congrFun (congrFun (good (fun _ _ => z)) i) j
      simp only [lift, enc, Int.emod_eq_of_lt hi hi', Int.emod_eq_of_lt hj hj'] at e
      rw [← e s, ← e t,h i j hi hi' hj hj']
    have et := congrArg ((Coded.fin n).sum (Coded.fin n)).dec eq
    simpa only [tag, Coded.dec_enc, Bool.false_eq_true, ite_false, Sum.inl.injEq] using et
  · intro c
    have e : lift (iter small.step g (enc w code c)) = lift (enc w code (A.step c)) := by
      rw [lift_iter, good, run, load_step A c false, good]
      rfl
    funext x y
    simpa only [lift, leftInverse] using congrArg pack (congrFun (congrFun e x) y)

/-- Any simulation of U restricts to V. -/
theorem replace {S : Type} {F : Automaton S} (h : Simulates F U) :
    Simulates F small ∧ IntrinsicallyUniversal F :=
  ⟨h.trans restriction, small_universal.of_simulates (h.trans restriction)⟩

#print axioms small_universal
#print axioms replace
end CA.SmallStreet

/-! ## A smaller physical certificate
Use the same seam histories and the same assembly lemma as for U. -/
namespace CA.SmallStreet

def shown (i j : Bool) (k : Planar) (b : Bool) : Tile Planar :=
  expand (fun _ _ => (k,b)) i j

/-- Two kinds × four orientations × two shown signals × four input pairs. -/
def Checks (T : TileSet) (r : Rule) : Prop :=
  ∀ k i j b h v, let t := shown i j k b
    T.run r t.kind i j t.h t.v h v = true

variable (T : TileSet)

/-- A 64-run certificate suffices with injectivity on the compact code. -/
theorem runs64 (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : Checks T r)
    (inj : BlockInjective (2*T.W) (fun s => T.quadPicture (expand s))) :
    Runs r.ca.step small.step (2*T.W) T.G := by
  refine ⟨_,by omega,hG,inj,?_⟩
  intro c
  let d := unquads (lift c)
  have h := T.assembly_of_runs r hW d (fun i j => by
    let z := c (i / 2) (j / 2) (odd' i) (odd' j)
    exact runs z.1 (odd' i) (odd' j) z.2 _ _)
  have hd : quads d = lift c := quads_unquads _
  rw [T.layout_quads hW,T.layout_quads hW,← quads_step,hd,← lift_step] at h
  exact h

theorem universal64 (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : Checks T r)
    (inj : BlockInjective (2*T.W) (fun s => T.quadPicture (expand s))) :
    IntrinsicallyUniversal r.ca :=
  small_universal.of_simulates (runs64 T r hW hG runs inj).sim

/-- For a new host, distinguish just four pictures in each orientation. -/
theorem of_four_pictures (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : Checks T r)
    (pictures : T.Distinguishes (fun i j (p : Planar × Bool) => shown i j p.1 p.2)) :
    IntrinsicallyUniversal r.ca :=
  universal64 T r hW hG runs (T.quadInjective hW pictures)

#print axioms of_four_pictures
#print axioms universal64
end CA.SmallStreet

/-! ## Neither of these two kinds suffices by itself
The next results apply to every configuration using only the specified
kind. Repeating a gate everywhere cannot simulate even a three-cycle.
After four ticks the scalar signal can only decrease. -/
namespace CA.SmallStreet

def uniform (k : Planar) (c : Config Cell) : Prop :=
  ∀ x y i j, (c x y i j).1 = k

theorem persists {k : Planar} {c : Config Cell} (h : uniform k c) :
    uniform k (small.step c) := by
  intro x y i j
  cases i <;> cases j <;>
    simp only [small, pack, expand, Automaton.step, U, Street, quadRule,
      tileOut, List.get, ite_true, Bool.false_eq_true, ite_false, Int.add_zero] <;>
    split <;> simp_all [uniform]

theorem signal {k : Planar} {c : Config Cell} (h : uniform k c) (x y : Int)
    (i j : Bool) :
    (small.step c x y i j).2 = true →
    if k = .gate then
      (c (if i = j then (if i then x+1 else x-1) else x) y (!i) j).2 = true ∧ i = j ∨
      (c x y i (!j)).2 = true ∧ i ≠ j
    else False := by
  unfold uniform at h
  cases k <;> cases i <;> cases j <;>
    simp only [small,pack,expand,Automaton.step,U,Street,quadRule,tileOut,List.get,Planar.out,h,Int.add_zero] <;> simp [Int.sub_eq_add_neg] <;> exact fun a _ => a

theorem gate_four {c : Config Cell} (h : uniform .gate c) (x y : Int) (i j : Bool) :
    (iter small.step 4 c x y i j).2 = true → (c x y i j).2 = true := by
  have t {d : Config Cell} (hd : uniform .gate d) (u v : Int) (a b : Bool) :
      (small.step d u v a b).2 = true →
      (d (if a = b then (if a then u+1 else u-1) else u) v
        (if a = b then !a else a) (if a = b then b else !b)).2 = true := by
    have p := signal hd u v a b
    cases a <;> cases b <;> simpa using p
  have h1 := persists h
  have h2 := persists h1
  have h3 := persists h2
  intro hit
  have a := t h3 x y i j hit
  have b := t h2 _ _ _ _ a
  have d := t h1 _ _ _ _ b
  have e := t h _ _ _ _ d
  cases i <;> cases j <;> simpa using e

#print axioms gate_four

theorem persists_iter {k : Planar} {c : Config Cell} (h : uniform k c) (g : Nat) :
    uniform k (iter small.step g c) := by
  induction g generalizing c with
  | zero => exact h
  | succ g ih => exact ih (persists h)

theorem four {k : Planar} {c : Config Cell} (h : uniform k c) (x y : Int) (i j : Bool) :
    (iter small.step 4 c x y i j).2 = true → (c x y i j).2 = true := by
  cases k with
  | gate => exact gate_four h x y i j
  | pass =>
    intro hit
    have e := signal (persists_iter h 3) x y i j hit
    contradiction

theorem four_many {k : Planar} {c : Config Cell} (h : uniform k c) (g : Nat)
    (x y : Int) (i j : Bool) :
    (iter small.step (g*4) c x y i j).2 = true → (c x y i j).2 = true := by
  induction g with
  | zero => exact id
  | succ g ih =>
    rw [Nat.succ_mul, iter_add]
    exact fun hit => ih (four (persists_iter h (g*4)) x y i j hit)

def cycle : Automaton (Fin 3) :=
  ⟨[(0,0)], fun a => a ⟨0,by decide⟩ + 1⟩

/-- A block encoding with a single kind throughout cannot even implement
the ternary cycle. Repeating four simulated rounds advances it by one. -/
theorem noSingleKind (k : Planar) (w : Int) (g : Nat)
    (f : Fin 3 → Int → Int → Cell) (inj : BlockInjective w f)
    (all : ∀ c, uniform k (enc w f c))
    (run : ∀ c, iter small.step g (enc w f c) = enc w f (cycle.step c)) : False := by
  have next (a : Fin 3) :
      cycle.step (fun _ _ => a) = fun _ _ => a+1 := rfl
  have rounds (a : Fin 3) :
      iter small.step (g*4) (enc w f (fun _ _ => a)) =
      enc w f (fun _ _ => a+1) := by
    rw [show g*4 = g+g+g+g by omega, iter_add,iter_add,iter_add,
        run,next,run,next,run,next,run,next]
    rw [show a+1+1+1+1 = a+1 by revert a; decide]
  apply (show (0 : Fin 3) ≠ 1 by decide)
  apply inj
  intro x y hx hX hy hY
  funext i j
  have pos (a : Fin 3) : enc w f (fun _ _ => a) x y = f a x y := by
    simp only [enc,Int.emod_eq_of_lt hx hX, Int.emod_eq_of_lt hy hY]
  have mono (a : Fin 3) : (f (a+1) x y i j).2 = true → (f a x y i j).2 = true := by
    have m := four_many (all (fun _ _ => a)) g x y i j
    rwa [rounds,pos,pos] at m
  have kinds (a : Fin 3) : (f a x y i j).1 = k := by
    rw [←pos]
    exact all _ _ _ _ _
  exact Prod.ext ((kinds 0).trans (kinds 1).symm)
    (Bool.eq_iff_iff.mpr ⟨fun p => mono 1 (mono 2 p),mono 0⟩)

#print axioms noSingleKind
end CA.SmallStreet

/-! ## Exact costs
Every initial Full tile is dark or a fork displaying two ones.
Such configurations have predecessors even when the target has none. -/
namespace CA.SmallStreet
section
variable {n : Nat} (hn : 0 < n) (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n)
def ready (t : Tile Full) : Prop :=
  (t.h = false ∧ t.v = false) ∨ ((t.kind = .forkA ∨ t.kind = .forkB) ∧ t.h = true ∧ t.v = true)

theorem ready_init (z : Fin n) (x y : Int) : ready (patT hn f z x y) := by
  have hr := rowOf_at hn f z z z z z y
  have hc := colOf_at hn f z z z z z x
  have st : startH n z.val (rowOf hn y) x ∨ startV (half n : Nat) z.val (colOf hn x) y →
      rowOf hn y = .st z.val ∧ colOf hn x = .cOut z.val := by
    rw [← envOf_h hn f z z z z z]
    generalize rowOf hn y = r at *
    generalize colOf hn x = c at *
    cases r <;> cases c <;> simp only [startH,startV,or_self,false_or,or_false] <;>
      try exact False.elim
    all_goals
      simp only [StRow.At,StCol.At,Env.h,Env.B,envOf,StRow.st.injEq,StCol.cOut.injEq] at *
      have bound : (n : Int) ≤ (↑(n * (n * (n * (n * n)))) : Int) :=
        (envOf_ok hn f z z z z z).big
      omega
  unfold ready patT
  by_cases h : startH n z.val (rowOf hn y) x ∨ startV (half n : Nat) z.val (colOf hn x) y
  · obtain ⟨r,c⟩ := st h
    right
    refine ⟨?_,decide_eq_true ?_,decide_eq_true ?_⟩
    · simp only [r,c,kindOf,kindAt,ite_true,dress]
      split <;> simp [Full.sw]
    · rw [r]
      rw [c] at hc
      exact ⟨rfl,hc.1⟩
    · rw [c]
      rw [r] at hr
      exact ⟨rfl,by rw [← envOf_h hn f z z z z z]; exact hr.1⟩
  · exact .inl ⟨decide_eq_false (fun a => h (.inl a)),decide_eq_false (fun a => h (.inr a))⟩

end

/-- Both ports are separate in Full. At the beginning of a round, feed
each tile its displayed horizontal bit on both inputs. -/
theorem predFull (c : Config (Quad Full)) (ok : ∀ x y a b, ready (c x y a b)) :
    ∃ d, (Street Full.out).step d = c := by
  let d : Config (Quad Full) := fun x y a b =>
    ⟨(c x y a b).kind,
      (c (if a = b then x else if b then x-1 else x+1) y (!a) b).h,
      (c x (if a = b then y else if a then y-1 else y+1) a (!b)).h⟩
  have key (t : Tile Full) (h : ready t) (e : Bool) :
      tileOut Full.out e t.kind t.h t.h = t := by
    obtain ⟨k,h,v⟩ := t
    simp only [ready] at *
    rcases ‹_ ∨ _› with ⟨rfl,rfl⟩ | ⟨hk,rfl,rfl⟩
    · cases e <;> cases k <;> rfl
    · rcases hk with rfl | rfl <;> cases e <;> rfl
  refine ⟨d,?_⟩
  funext x y a b
  cases a <;> cases b <;>
    simp only [Automaton.step,Street,quadRule,List.get,d] <;>
    simp [show x + -1 + 1 = x by omega,show y + -1 + 1 = y by omega,key _ (ok ..)]

/-- The restriction retains the original side and delay at every positive size. -/
theorem compact_vn_exact {n : Nat} (hn : 0 < n)
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n) :
    Runs small.step (VN f).step (13 * (half n : Nat)) (21 * period n) := by
  obtain ⟨φ,hw,hg,inj,run⟩ := blocks13_exact
  obtain ⟨hW,hG,inj',run'⟩ := waveRealizes hn f
  let W := (half n : Int)
  let code := fun (z : Fin n) i j =>
    pack (φ (waveCode hn f z (i / 13) (j / 13)) (i % 13) (j % 13))
  have good (c : Config (Fin n)) :
      lift (enc (13 * W) code c) = enc 13 φ (enc W (waveCode hn f) c) := by
    have h : enc (13 * W) code c = project (enc 13 φ (enc W (waveCode hn f) c)) := by
      funext x y
      simp only [enc,code,project,ediv_block _ _ _ hw,emod_block,emod_ediv_block _ _ _ hw]
    obtain ⟨d,prev⟩ := predFull (enc W (waveCode hn f) c) (fun _ _ _ _ => ready_init hn f _ _ _)
    rw [h,←prev,←run]
    exact image _
  refine ⟨code,Int.mul_pos hw hW,Nat.mul_pos hg hG,?_,?_⟩
  · intro s t he
    have eq : enc (13*W) code (fun _ _ => s) = enc (13*W) code (fun _ _ => t) := by
      funext x y
      have hpos := Int.mul_pos hw hW
      exact he _ _ (Int.emod_nonneg _ (Int.ne_of_gt hpos)) (Int.emod_lt_of_pos _ hpos)
        (Int.emod_nonneg _ (Int.ne_of_gt hpos)) (Int.emod_lt_of_pos _ hpos)
    have e := congrArg lift eq
    rw [good,good] at e
    apply inj'
    intro i j hi hi' hj hj'
    apply inj
    intro a b ha ha' hb hb'
    have k := congrFun (congrFun e (a+13*i)) (b+13*j)
    simpa only [enc,W,Int.add_mul_ediv_left _ _ (Int.ne_of_gt hw),
      Int.add_mul_emod_self_left,Int.emod_eq_of_lt ha ha',Int.emod_eq_of_lt hb hb',
      Int.ediv_eq_zero_of_lt ha ha',Int.ediv_eq_zero_of_lt hb hb',Int.zero_add,
      Int.emod_eq_of_lt hi hi',Int.emod_eq_of_lt hj hj'] using k
  · intro c
    have many (k : Nat) (d : Config (Quad Full)) :
        iter U.step (21*k) (enc 13 φ d) = enc 13 φ (iter (Street Full.out).step k d) := by
      induction k generalizing d with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ,Nat.add_comm,iter_add,run,ih]; rfl
    have e : lift (iter small.step (21*period n) (enc (13*W) code c)) =
        lift (enc (13*W) code ((VN f).step c)) := by
      rw [lift_iter,good,good,many,run']
    funext x y
    simpa only [lift,leftInverse] using congrArg pack (congrFun (congrFun e x) y)

theorem compact_binary_exact (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2) :
    Runs small.step (VN f).step 1274 8232 :=
  compact_vn_exact (n := 2) (by decide) f

#print axioms compact_binary_exact
end CA.SmallStreet
