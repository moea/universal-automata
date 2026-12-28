import Universal.SmallStreet

/-! A checkerboard restriction of the one-bit street.
Each projected alphabet has four static program bits and two live data bits.
The off-diagonal version alone is intrinsically universal. -/
namespace CA.SmallStreet.Checker

def mask (q : Bool) (s : Cell) : Cell := fun i j =>
  if (i == j) = q then s i j else ((s i j).1, false)

def Layer (q : Bool) := {s : Cell // mask q s = s}

def cut (q : Bool) (s : Cell) : Layer q := ⟨mask q s, by
  funext i j
  simp only [mask]
  split <;> rfl⟩

def view (q : Bool) (c : Config Cell) : Config (Layer q) :=
  fun x y => cut q (c x y)

def forget (q : Bool) (c : Config (Layer q)) : Config Cell :=
  fun x y => (c x y).val

theorem alternate (q : Bool) (c : Config Cell) :
    small.step (forget q (view q c)) = forget (!q) (view (!q) (small.step c)) := by
  funext x y i j
  cases q <;> cases i <;> cases j <;>
    simp [small, forget, view, cut, mask, pack, expand, U, Street, Automaton.step, quadRule,
      tileOut] <;>
    split <;> simp_all [Planar.out] <;> split <;> simp_all

def tick (q : Bool) (c : Config (Layer q)) :=
  view q (small.step (small.step (forget q c)))

theorem tick_view (q : Bool) (c : Config Cell) :
    tick q (view q c) = view q (small.step (small.step c)) := by
  unfold tick
  rw [alternate, alternate, Bool.not_not]
  funext x y
  exact Subtype.ext (cut q _).property

theorem many (q : Bool) (c : Config Cell) (g : Nat) :
    iter (tick q) g (view q c) = view q (iter small.step (2*g) c) := by
  induction g generalizing c with
  | zero => rfl
  | succ g ih => rw [iter,tick_view,ih,Nat.mul_succ,Nat.add_comm,iter_add]; rfl

def localV (o w e u d : Cell) : Cell :=
  pack (quadRule Planar.out (expand o) (expand u) (expand e) (expand d) (expand w))

theorem localV_step (c : Config Cell) : (VN localV).step c = small.step c := by
  funext x y
  rw [VN_step]
  simp only [localV,small,Automaton.step,U,Street,List.get,Int.add_zero,Int.sub_eq_add_neg]

/-- Check five rows of the truth table per oriented tile. -/
def Checks40 (T : TileSet) (r : Rule) : Prop :=
  ∀ k i j b h v, (b = false ∨ (h = false ∧ v = false)) →
    let t := shown i j k b
    T.run r t.kind i j t.h t.v h v = true

theorem off {q : Bool} (c : Config (Layer q)) (i j : Int)
    (e : (odd' i == odd' j) ≠ q) :
    (forget q c (i/2) (j/2) (odd' i) (odd' j)).2 = false := by
  have h := congrFun (congrFun (c (i/2) (j/2)).property (odd' i)) (odd' j)
  simpa [forget,mask,e] using congrArg Prod.snd h.symm

theorem dark {q : Bool} (c : Config (Layer q)) (i j : Int)
    (e : (odd' i == odd' j) ≠ q) :
    let t := unquads (lift (forget q c)) i j
    t.h = false ∧ t.v = false := by
  have h := off c i j e
  change (expand (forget q c (i/2) (j/2)) (odd' i) (odd' j)).h = false ∧
    (expand (forget q c (i/2) (j/2)) (odd' i) (odd' j)).v = false
  unfold expand
  generalize forget q c (i/2) (j/2) (odd' i) (odd' j) = t at *
  obtain ⟨k,b⟩ := t
  cases k <;> cases b <;> simp_all <;> split <;> simp

theorem guard {q : Bool} (c : Config (Layer q)) (i j : Int) :
    let d := unquads (lift (forget q c))
    (forget q c (i/2) (j/2) (odd' i) (odd' j)).2 = false ∨
      (inR d i j = false ∧ inC d i j = false) := by
  by_cases e : (odd' i == odd' j) = q
  · subst q
    have prev (k : Int) : odd' (k-1) = !odd' k := by
      have h := odd_succ (k-1)
      rw [show k-1+1=k by omega] at h
      simp [h]
    right
    constructor
    · unfold inR
      split
      · exact (dark c _ _ (by rw [prev]; cases odd' i <;> cases odd' j <;> decide)).1
      · exact (dark c _ _ (by rw [odd_succ]; cases odd' i <;> cases odd' j <;> decide)).1
    · unfold inC
      split
      · exact (dark c _ _ (by rw [prev]; cases odd' i <;> cases odd' j <;> decide)).2
      · exact (dark c _ _ (by rw [odd_succ]; cases odd' i <;> cases odd' j <;> decide)).2
  · exact .inl (off c i j e)

variable {T : TileSet} {r : Rule}

def plot (T : TileSet) (c : Config Cell) :=
  enc (2*T.W) (fun s => T.quadPicture (expand s)) c

theorem once (hw : 0 < T.W) (runs : Checks40 T r) (q : Bool) (c : Config (Layer q)) :
    iter r.ca.step T.G (plot T (forget q c)) = plot T (small.step (forget q c)) := by
  let d := unquads (lift (forget q c))
  have h := T.assembly_of_runs r hw d (fun i j => by
    let z := forget q c (i / 2) (j / 2) (odd' i) (odd' j)
    exact runs z.1 (odd' i) (odd' j) z.2 _ _ (guard c i j))
  have hd : quads d = lift (forget q c) := quads_unquads _
  rw [T.layout_quads hw,T.layout_quads hw,← quads_step,hd,← lift_step] at h
  exact h

theorem forget_view (q : Bool) (c : Config (Layer q)) :
    forget q (view q (forget q c)) = forget q c := by
  funext x y
  exact (c x y).property

theorem twice (hw : 0 < T.W) (hg : 0 < T.G) (runs : Checks40 T r)
    (inj : BlockInjective (2*T.W) (fun s => T.quadPicture (expand s))) (q : Bool) :
    Runs r.ca.step (tick q) (2*T.W) (T.G + T.G) := by
  refine ⟨fun s i j => T.quadPicture (expand s.val) i j,by omega,by omega,?_,?_⟩
  · intro s t e
    exact Subtype.ext (inj _ _ e)
  · intro c
    change iter _ _ (plot T (forget q c)) = plot T (forget q (tick q c))
    have h := alternate q (forget q c)
    rw [forget_view] at h
    rw [iter_add, once hw runs, h, once hw runs, alternate, Bool.not_not]
    rfl

/-- In any quad, its off-diagonal outputs use only the quad itself.
A second update needs only those outputs from the four neighbouring quads. -/
def layerRule (q : Bool) (o w e u d : Layer q) : Layer q :=
  let same := fun z : Layer q => localV z.val z.val z.val z.val z.val
  cut q (localV (localV o.val w.val e.val u.val d.val) (same w) (same e) (same u) (same d))

theorem layer_step (q : Bool) : (VN (layerRule q)).step = tick q := by
  funext c x y
  unfold tick view
  rw [← localV_step,← localV_step,VN_step]
  simp only [layerRule,VN_step,forget]
  apply congrArg (cut q)
  funext i j
  cases i <;> cases j <;> rfl

end CA.SmallStreet.Checker

namespace CA.SmallStreet.Storage
open Checker
variable {n : Nat} (hn : 0 < n)
  (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n)

def oddCode (a : Fin n) (x y : Int) := cut false (code hn f a x y)

theorem odd_step (c : Config (Fin n)) :
    iter (tick false) (delay n / 2) (enc (width n) (oddCode hn f) c) =
      enc (width n) (oddCode hn f) ((VN f).step c) := by
  change iter (tick false) _ (view false (enc (width n) (code hn f) c)) = _
  rw [Checker.many, show 2 * (delay n / 2) = delay n by unfold delay period; omega, code_step]
  rfl

section
include hn
/-- Retain only odd sites, sampling every second update. -/
theorem checker_exact :
    Runs (VN (layerRule false)).step (VN f).step (width n) (delay n / 2) := by
  rw [layer_step]
  refine ⟨fun z x y => cut false (code hn f z x y), by unfold width half; omega,
    by unfold delay period; omega, ?_, ?_⟩
  · intro a b h
    obtain ⟨h1,h2,h3,h4⟩ := inside a
    exact decoded hn f (congrArg (fun t : Layer false => (t.val true false).2)
      (h _ _ h1 h2 h3 h4))
  · exact odd_step hn f

end

/- The 40-run test can require just two different pictures, for a gate at
one orientation. The same north exit provides a direct decoder. -/

def paint (T : TileSet) (s : Layer false) := T.quadPicture (expand s.val)

variable {T : TileSet} {r : Rule}

theorem paint_step (hw : 0 < T.W) (runs : Checks40 T r) (c : Config (Layer false)) :
    iter r.ca.step (T.G + T.G) (enc (2*T.W) (paint T) c) =
    enc (2*T.W) (paint T) (tick false c) := by
  change iter _ _ (plot T (forget false c)) = plot T (forget false (tick false c))
  have h := alternate false (forget false c)
  rw [forget_view] at h
  rw [iter_add, once hw runs, h, once hw runs, alternate]
  rfl

def gatePixel (T : TileSet) (b : Bool) (x y : Int) :=
  T.box.cell (T.pic true false ⟨.gate,b,b⟩) x y

def seesGate (T : TileSet) : Prop :=
  ∃ x y : Int, 0 ≤ x ∧ x < T.W ∧ 0 ≤ y ∧ y < T.W ∧
    gatePixel T false x y ≠ gatePixel T true x y

theorem observe (z a : Fin n) (x y : Int)
    (hx : 0 ≤ x) (hx' : x < T.W) (hy : 0 ≤ y) (hy' : y < T.W) :
    paint T (oddCode hn f a (i z) (j z)) (T.W+x) y =
    gatePixel T (decide (z = a)) x y := by
  have x0 := Int.ediv_eq_zero_of_lt hx hx'
  have y0 := Int.ediv_eq_zero_of_lt hy hy'
  have x1 : ((T.W:Int)+x) / T.W = 1 := by
    rw [Int.add_ediv_of_dvd_left (Int.dvd_refl _), Int.ediv_self (by omega), x0, Int.add_zero]
  have active : (oddCode hn f a (i z) (j z)).val true false = (.gate,decide (z = a)) :=
    north_bit hn f z a
  simp only [paint,TileSet.quadPicture,x1,y0,Int.add_emod_left,
    Int.emod_eq_of_lt hx hx',Int.emod_eq_of_lt hy hy',show odd' 1 = true by rfl,
    show odd' 0 = false by rfl,expand,active]
  rfl


private theorem locate {a b u v : Int} (ha : 0 < a) (hu : 0 ≤ u) (hu' : u < b)
    (hv : 0 ≤ v) (hv' : v < a) :
    0 ≤ v + a*u ∧ v + a*u < a*b ∧ (v + a*u) / a = u ∧ (v + a*u) % a = v := by
  have lo := Int.mul_nonneg (Int.le_of_lt ha) hu
  have hi : a * (u+1) ≤ a * b := Int.mul_le_mul_of_nonneg_left hu' (Int.le_of_lt ha)
  rw [Int.mul_add,Int.mul_one] at hi
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt ha), Int.ediv_eq_zero_of_lt hv hv',Int.zero_add]
  · rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt hv hv']

include hn in
theorem physical (hw : 0 < T.W) (hg : 0 < T.G) (runs : Checks40 T r) (visible : seesGate T) :
    Runs r.ca.step (VN f).step (2*T.W * width n) ((T.G+T.G) * (delay n / 2)) := by
  let φ := fun a x y =>
    paint T (oddCode hn f a (x/(2*T.W)) (y/(2*T.W))) (x%(2*T.W)) (y%(2*T.W))
  have pos : (0 : Int) < 2*T.W := by omega
  have both (c : Config (Fin n)) :
      enc (2*T.W * width n) φ c = enc (2*T.W) (paint T) (enc (width n) (oddCode hn f) c) := by
    funext x y
    simp only [enc,φ,ediv_block _ _ _ pos,emod_block,emod_ediv_block _ _ _ pos]
  refine ⟨φ, Int.mul_pos pos (by unfold width half; omega),
    Nat.mul_pos (by omega) (by unfold delay period; omega),?_,?_⟩
  · intro a b h
    obtain ⟨x,y,hx,hx',hy,hy',diff⟩ := visible
    obtain ⟨lo,hi,lo',hi'⟩ := inside a
    obtain ⟨x1,x2,x3,x4⟩ := locate (b := width n) (u := i a) (v := T.W + x)
      pos lo hi (by omega) (by omega)
    obtain ⟨y1,y2,y3,y4⟩ := locate (b := width n) (u := j a) (v := y)
      pos lo' hi' (by omega) (by omega)
    have e := h _ _ x1 x2 y1 y2
    by_cases eq : a = b
    · exact eq
    · simp only [φ,x3,y3,x4,y4,observe hn f _ _ _ _ hx hx' hy hy',eq,decide_false,
        eq_self,decide_true] at e
      exact False.elim (diff e.symm)
  · intro c
    rw [both,both,iter_scaled (paint_step hw runs),odd_step]

/-- Forty local runs plus a single distinct pair suffice for intrinsic universality. -/
theorem two_pictures (hw : 0 < T.W) (hg : 0 < T.G)
    (runs : Checks40 T r) (visible : seesGate T) : IntrinsicallyUniversal r.ca :=
  universal_of_vn fun h g => (physical h g hw hg runs visible).sim

#print axioms two_pictures
end CA.SmallStreet.Storage

namespace CA.SmallStreet.Checker
variable {T : TileSet} {r : Rule}

theorem projected {n : Nat} (hn : 0 < n)
    (fn : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n) :
    Sim (tick false) (VN fn).step := by
  rw [← layer_step]
  exact (Storage.checker_exact hn fn).sim

theorem universal40 (hw : 0 < T.W) (hg : 0 < T.G) (runs : Checks40 T r)
    (inj : BlockInjective (2*T.W) (fun s => T.quadPicture (expand s))) :
    IntrinsicallyUniversal r.ca := by
  apply universal_of_vn
  intro m hm fn
  exact Sim.trans ⟨_,_,twice hw hg runs inj false⟩ (projected hm fn)

theorem four_pictures (hw : 0 < T.W) (hg : 0 < T.G) (runs : Checks40 T r)
    (pictures : T.Distinguishes (fun i j (p : Planar × Bool) => shown i j p.1 p.2)) :
    IntrinsicallyUniversal r.ca :=
  universal40 hw hg runs (T.quadInjective hw pictures)

#print axioms four_pictures

/-- A specific intrinsically universal 64-state von Neumann rule. -/
theorem one_layer : IntrinsicallyUniversal (VN (layerRule false)) := by
  apply universal_of_vn
  intro m hm fn
  unfold Simulates
  rw [layer_step]
  exact projected hm fn

#print axioms one_layer


def boolCode : Coded Bool :=
  ⟨2,fun b => if b then 1 else 0,fun i => i == 1,fun b => by cases b <;> rfl⟩

def kindCode : Coded Planar :=
  ⟨2,fun k => if k = .pass then 1 else 0,fun i => if i = 1 then .pass else .gate,
    fun k => by cases k <;> rfl⟩

def sixBits : Coded (Layer false) :=
  let t := kindCode.prod boolCode
  let p := (kindCode.prod kindCode).prod (t.prod t)
  ⟨p.m, fun s => p.enc (((s.val false false).1,(s.val true true).1),
                       (s.val false true,s.val true false)),
    fun i => cut false (fun
      | false, false => ((p.dec i).1.1,false)
      | true, true => ((p.dec i).1.2,false)
      | false, true => (p.dec i).2.1
      | true, false => (p.dec i).2.2),
    fun s => by
      simp only [p.dec_enc]
      apply Subtype.ext
      exact Eq.trans (by funext i j; cases i <;> cases j <;> rfl : _ = mask false s.val) s.property⟩

def packed (o w e u d : Fin sixBits.m) : Fin sixBits.m :=
  let a := sixBits
  a.enc (layerRule false (a.dec o) (a.dec w) (a.dec e) (a.dec u) (a.dec d))

def rule64 : Fin 64 → Fin 64 → Fin 64 → Fin 64 → Fin 64 → Fin 64 := packed

theorem universal_rule64 : IntrinsicallyUniversal (VN rule64) := by
  change IntrinsicallyUniversal (VN packed)
  apply one_layer.of_simulates
  apply Sim.cellwise sixBits.enc
    (fun s t e => by rw [←sixBits.dec_enc s,e,sixBits.dec_enc]) 1 (by decide)
  intro c
  funext x y
  simp only [iter,VN_step,packed,sixBits.dec_enc]

#print axioms universal_rule64

end CA.SmallStreet.Checker
