import Universal.Crossing
import Universal.Tiles

/-! The one-signal restriction V of U. Appendix B and Section 7.
The two-wave code has a predecessor, so V has the same costs for cross rules.
The general routing lemma then handles every finite neighbourhood. -/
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
  unfold U
  funext x y i j
  cases i <;> cases j <;>
    simp only [lift, project, pack, expand, Street, Automaton.step, quadRule,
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

end CA.SmallStreet

/-! ## Exact costs
Every initial Full tile is dark or a fork displaying two ones.
Such configurations have predecessors even when the target has none. -/
namespace CA.SmallStreet
open WaveGeometry
section
variable {n : Nat} (hn : 0 < n) (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n)
def ready (t : Tile Full) : Prop :=
  (t.h = false ∧ t.v = false) ∨ ((t.kind = .forkA ∨ t.kind = .forkB) ∧ t.h = true ∧ t.v = true)

/-- Read the two street labels at a storage site from the geometry alone. -/
private theorem store_classes (z : Fin n) :
    rowOf n ((geometry n).yStore z.val) = .st z.val ∧
    colOf n ((geometry n).xZ z.val) = .cOut z.val := by
  have hr := rowOf_at n ((geometry n).yStore z.val)
  have hc := colOf_at n ((geometry n).xZ z.val)
  constructor
  · generalize rowOf n _ = r at *
    cases r <;> simp only [StRow.At, yOwn, yStore, yEndB, yB, yA, yEndA, yWest, ySouth,
      WaveGeometry.h, WaveGeometry.B, geometry, StRow.st.injEq] at hr ⊢ <;> omega
  · generalize colOf n _ = c at *
    cases c <;> simp only [StCol.At, xW, xZ, xO, xD, xN, xT, xE, xS,
      WaveGeometry.h, geometry, StCol.cOut.injEq] at hc ⊢ <;> omega

theorem ready_init (z : Fin n) (x y : Int) : ready (patT hn f z x y) := by
  by_cases lit : (geometry n).stores z.val x y
  · refine .inr ⟨?_, decide_eq_true lit, decide_eq_true lit⟩
    obtain ⟨rfl, rfl⟩ := lit
    obtain ⟨hr, hc⟩ := store_classes z
    simp only [patT, hr, hc, kindOf, kindAt, ite_true, dress]
    split <;> simp [Full.sw]
  · exact .inl ⟨decide_eq_false lit, decide_eq_false lit⟩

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

namespace Storage
variable {n : Nat} (hn : 0 < n)
  (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n)

def width (n : Nat) : Int := 13 * (half n : Int)
def delay (n : Nat) := 21 * period n

def code (z : Fin n) (i j : Int) : Cell :=
  pack (quad13 (waveCode hn f z (i / 13) (j / 13)) (i % 13) (j % 13))

theorem code_step (c : Config (Fin n)) :
    iter small.step (delay n) (enc (width n) (code hn f) c) =
      enc (width n) (code hn f) ((VN f).step c) := by
  let W := (half n : Int)
  have hw : (0 : Int) < 13 := by decide
  have good (d : Config (Fin n)) :
      lift (enc (width n) (code hn f) d) = enc 13 quad13 (enc W (waveCode hn f) d) := by
    have h : enc (width n) (code hn f) d =
        project (enc 13 quad13 (enc W (waveCode hn f) d)) := by
      have hW : 0 < W := by unfold W half; omega
      rw [← enc_comp hw hW]
      rfl
    obtain ⟨e,prev⟩ := predFull (enc W (waveCode hn f) d) (fun _ _ _ _ => ready_init hn f _ _ _)
    rw [h,←prev,←quad13_step]
    exact image _
  have e : lift (iter small.step (delay n) (enc (width n) (code hn f) c)) =
      lift (enc (width n) (code hn f) ((VN f).step c)) := by
    rw [lift_iter,good,good,delay,iter_scaled quad13_step,(waveRealizes hn f).2.2.2]
  funext x y
  simpa only [lift,leftInverse] using congrArg pack (congrFun (congrFun e x) y)

/-- The north exit of the storage operation for z, measured in quads of tiles.
Its tile has local index (true, false) in its quad. -/
def i (z : Fin n) : Int := 13 * (2 * (n : Int) - 1 - z.val) + 9
def j (z : Fin n) : Int := 13 * ((half n : Int) / 2 + 1 + z.val)

theorem inside (z : Fin n) :
    0 ≤ i z ∧ i z < width n ∧ 0 ≤ j z ∧ j z < width n := by
  unfold i j width half
  omega

/-- North exits for this orientation are gates, with the stored signal equal
to the vertical bit of the operation. -/
theorem north_exit : ∀ (q : Tile Full),
    (pat13 true false q 6 0).kind = .gate ∧ (pat13 true false q 6 0).h = q.v := by
  rintro ⟨k,h,v⟩
  cases k <;> cases h <;> cases v <;> decide +kernel

/-- Each operation begins with either both bits on or both off.
The north gate reads the one-hot bit. -/
theorem north_bit (z a : Fin n) :
    code hn f a (i z) (j z) true false = (.gate,decide (z = a)) := by
  have ri : i z % 13 = 9 := by unfold i; omega
  have rj : j z % 13 = 0 := by unfold j; omega
  have e (q : Quad Full) :
      pack (quad13 q 9 0) true false = (.gate, (q true false).v) :=
    Prod.ext (north_exit (q true false)).1 (north_exit (q true false)).2
  have r := ready_init hn f a (2*(i z/13)+1) (2*(j z/13)+0)
  have hv : (waveCode hn f a (i z/13) (j z/13) true false).v =
      (waveCode hn f a (i z/13) (j z/13) true false).h := by
    rcases r with ⟨h,v⟩ | ⟨_,h,v⟩ <;> exact v.trans h.symm
  unfold code
  rw [ri,rj,e,hv]
  apply congrArg (Prod.mk Planar.gate)
  simp only [waveCode,patT,Bool.false_eq_true,ite_true,ite_false]
  apply decide_eq_decide.mpr
  simp only [WaveGeometry.stores, WaveGeometry.xZ, WaveGeometry.yStore,
    WaveGeometry.h, geometry, Fin.ext_iff]
  unfold i j half
  omega

theorem decoded {a b : Fin n} (h : (code hn f a (i a) (j a) true false).2 =
    (code hn f b (i a) (j a) true false).2) : a = b := by
  simpa only [north_bit,decide_eq_decide,iff_true,true_iff,eq_self] using h

end Storage

/-- The restriction retains the original side and delay at every positive size. -/
theorem compact_vn_exact {n : Nat} (hn : 0 < n)
    (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n) :
    Runs small.step (VN f).step (13 * (half n : Nat)) (21 * period n) := by
  refine ⟨Storage.code hn f, by unfold half; omega, by unfold period; omega, ?_, Storage.code_step hn f⟩
  intro a b h
  obtain ⟨hx,hx',hy,hy'⟩ := Storage.inside a
  exact Storage.decoded hn f (congrArg (fun s : Cell => (s true false).2) (h _ _ hx hx' hy hy'))

theorem compact_binary_exact (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2) :
    Runs small.step (VN f).step 650 4200 :=
  compact_vn_exact (n := 2) (by decide) f

#print axioms compact_binary_exact
end CA.SmallStreet

namespace CA.SmallStreet

theorem small_universal : IntrinsicallyUniversal small :=
  universal_of_vn fun h f => (compact_vn_exact h f).sim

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
def Checks (T : TileSet) (r : Rule) (F : BlinkTiles.Film := T.wireFilm) : Prop :=
  ∀ k i j b h v, let t := shown i j k b
    BlinkTiles.run T F r t.kind i j t.h t.v h v = true

variable (T : TileSet) {F : BlinkTiles.Film}

/-- A 64-run certificate suffices with injectivity on the compact code. -/
theorem runs64 (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : Checks T r F)
    (inj : BlockInjective (2*T.W) (fun s => T.quadPicture (expand s))) :
    Runs r.ca.step small.step (2*T.W) T.G := by
  refine ⟨_,by omega,hG,inj,?_⟩
  intro c
  let d := unquads (lift c)
  have h := BlinkTiles.assembly_of_runs T F r hW d (fun i j => by
    let z := c (i / 2) (j / 2) (odd' i) (odd' j)
    exact runs z.1 (odd' i) (odd' j) z.2 _ _)
  have hd : quads d = lift c := quads_unquads _
  rw [T.layout_quads hW,T.layout_quads hW,← quads_step,hd,← lift_step] at h
  exact h

theorem universal_64_runs (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : Checks T r F)
    (inj : BlockInjective (2*T.W) (fun s => T.quadPicture (expand s))) :
    IntrinsicallyUniversal r.ca :=
  small_universal.of_simulates (runs64 T r hW hG runs inj).sim

/-- Compatibility spelling. Use `universal_64_runs` to state the unit explicitly. -/
theorem universal64 (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : Checks T r F)
    (inj : BlockInjective (2*T.W) (fun s => T.quadPicture (expand s))) :
    IntrinsicallyUniversal r.ca :=
  universal_64_runs T r hW hG runs inj

/-- For a new host, distinguish just four pictures in each orientation. -/
theorem of_four_pictures (r : Rule) (hW : 0 < T.W) (hG : 0 < T.G)
    (runs : Checks T r F)
    (pictures : T.Distinguishes (fun i j (p : Planar × Bool) => shown i j p.1 p.2)) :
    IntrinsicallyUniversal r.ca :=
  universal_64_runs T r hW hG runs (T.quadInjective hW pictures)

#print axioms of_four_pictures
#print axioms universal_64_runs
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
  unfold small U
  intro x y i j
  cases i <;> cases j <;>
    simp only [pack, expand, Automaton.step, Street, quadRule,
      tileOut, List.get, ite_true, Bool.false_eq_true, ite_false, Int.add_zero] <;>
    split <;> simp_all [uniform]

theorem signal {k : Planar} {c : Config Cell} (h : uniform k c) (x y : Int)
    (i j : Bool) :
    (small.step c x y i j).2 = true →
    if k = .gate then
      (c (if i = j then (if i then x+1 else x-1) else x) y (!i) j).2 = true ∧ i = j ∨
      (c x y i (!j)).2 = true ∧ i ≠ j
    else False := by
  unfold small U
  unfold uniform at h
  cases k <;> cases i <;> cases j <;>
    simp only [pack,expand,Automaton.step,Street,quadRule,tileOut,List.get,Planar.out,h,Int.add_zero] <;> simp [Int.sub_eq_add_neg] <;> exact fun a _ => a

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
