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

/-- An extra control state makes the projected normal symbols all
distinguishable if even one pair is distinguishable. -/
def extend {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n)
    (o w e u d : Fin (n+1)) : Fin (n+1) :=
  if ho : o.val < n then
    if hw : w.val < n then
      if he : e.val < n then
        if hu : u.val < n then
          if hd : d.val < n then
            (f ⟨_,ho⟩ ⟨_,hw⟩ ⟨_,he⟩ ⟨_,hu⟩ ⟨_,hd⟩).castSucc
          else o
        else o
      else if o = w then u else d
    else o
  else o

def normal {n : Nat} (c : Config (Fin n)) : Config (Fin (n+1)) :=
  fun x y => (c x y).castSucc

theorem extend_normal {n : Nat} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n)
    (c : Config (Fin n)) :
    (VN (extend f)).step (normal c) = normal ((VN f).step c) := by
  funext x y
  simp [normal,VN_step,extend]

variable {n : Nat} {f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n}
         {W : Int}

/-- If a projection confounds two normal states, its context closure
confounds every pair. The east neighbour switches to a comparison. -/
theorem collision {S R : Type} {F : Config R → Config S}
    {ψ : Fin (n+1) → Int → Int → R}
    {φ : Fin (n+1) → Int → Int → S}
    (run : ∀ c, F (enc W ψ c) = enc W φ ((VN (extend f)).step c))
    (bad : ¬BlockInjective W (fun z : Fin n => ψ z.castSucc))
    (u d : Fin n) (i j : Int) (hi : 0 ≤ i) (hi' : i < W)
    (hj : 0 ≤ j) (hj' : j < W) :
    φ u.castSucc i j = φ d.castSucc i j := by
  unfold BlockInjective at bad
  obtain ⟨a,h⟩ := Classical.not_forall.mp bad
  obtain ⟨b,t⟩ := Classical.not_forall.mp h
  obtain ⟨e,ne⟩ := Classical.not_imp.mp t
  have hw : 0 < W := by omega
  let c := fun (z : Fin n) (x y : Int) =>
    if x = 1 then Fin.last n else if x = -1 then a.castSucc else
    if y = -1 then u.castSucc else if y = 1 then d.castSucc else z.castSucc
  have ce : enc W ψ (c a) = enc W ψ (c b) := by
    funext x y
    simp only [enc,c]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split
    · rfl
    exact e _ _ (Int.emod_nonneg _ (Int.ne_of_gt hw)) (Int.emod_lt_of_pos _ hw)
      (Int.emod_nonneg _ (Int.ne_of_gt hw)) (Int.emod_lt_of_pos _ hw)
  have ee := congrArg F ce
  rw [run,run] at ee
  have h := congrFun (congrFun ee i) j
  have ne2 : b.castSucc ≠ a.castSucc := fun h => ne (Fin.ext (congrArg (fun x : Fin (n+1) => x.val) h.symm))
  simpa [enc, Int.ediv_eq_zero_of_lt hi hi', Int.ediv_eq_zero_of_lt hj hj',
    Int.emod_eq_of_lt hi hi', Int.emod_eq_of_lt hj hj', VN_step, c, extend, ne2] using h

def pic (q : Bool) (φ : Fin (n+1) → Int → Int → Cell) (z : Fin n) (x y : Int) :=
  cut q (φ z.castSucc x y)

def localV (o w e u d : Cell) : Cell :=
  pack (quadRule Planar.out (expand o) (expand u) (expand e) (expand d) (expand w))

theorem localV_step (c : Config Cell) : (VN localV).step c = small.step c := by
  funext x y
  rw [VN_step]
  simp only [localV,small,Automaton.step,U,Street,List.get,Int.add_zero,Int.sub_eq_add_neg]

/-- The off-diagonal part of the first update stays inside each quad. -/
def after (s : Cell) := cut false (localV s s s s s)

theorem after_view (c : Config Cell) :
    (fun x y => after (c x y)) = view false (small.step c) := by
  funext x y
  apply Subtype.ext
  funext i j
  unfold view
  rw [←localV_step,VN_step]
  cases i <;> cases j <;> rfl

theorem projected (hn : 0 < n)
    (fn : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n) :
    Sim (tick false) (VN fn).step := by
  obtain ⟨φ,hw,hg,inj,run⟩ := compact_vn_exact (Nat.succ_pos n) (extend fn)
  let G := 21 * period (n+1)
  let w := (13 : Int) * ↑(half (n+1))
  have even : 2 * (G/2) = 21 * period (n+1) := by unfold G period; omega
  have step (q : Bool) (c : Config (Fin (n+1))) :
      iter (tick q) (G/2) (enc w (fun z x y => cut q (φ z x y)) c) =
      enc w (fun z x y => cut q (φ z x y)) ((VN (extend fn)).step c) := by
    change iter _ _ (view q (enc w φ c)) = _
    rw [many,even,run]
    rfl
  have good : ∃ q, BlockInjective w (pic q φ) := by
    apply Classical.byContradiction
    intro none
    simp only [not_exists] at none
    have all (q : Bool) := collision (step q) (none q)
    have n2 : 1 < n := by
      apply Classical.byContradiction
      intro z
      apply none false
      intro a b _
      omega
    let a : Fin n := ⟨0,hn⟩
    let b : Fin n := ⟨1,n2⟩
    have ab : a.castSucc = b.castSucc := by
      apply inj
      intro i j hi hi' hj hj'
      funext u v
      have e := all (u == v) a b i j hi hi' hj hj'
      simpa [cut,mask] using congrFun (congrFun (congrArg Subtype.val e) u) v
    exact (show a.castSucc ≠ b.castSucc by simp [a,b]) ab
  obtain ⟨q,hq⟩ := good
  have pos : 0 < G/2 := by change 0 < 21 * period (n+1) at hg; omega
  cases q
  · refine ⟨w,G/2,pic false φ,hw,pos,hq,?_⟩
    intro c
    have st := step false (normal c)
    rw [extend_normal] at st
    exact st
  · let ψ := fun z i j => after (φ z i j)
    have prev (c : Config (Fin (n+1))) :
        enc w ψ c = view false (small.step (enc w φ c)) := after_view _
    let F := fun d => view true (iter small.step (G-1) (forget false d))
    have bridge (c : Config (Fin (n+1))) :
        F (enc w ψ c) = enc w (fun z i j => cut true (φ z i j)) ((VN (extend fn)).step c) := by
      rw [prev]
      have h := alternate false (small.step (enc w φ c))
      have pos2 : G-1 = (2*(G/2-1))+1 := by omega
      unfold F
      rw [pos2,iter,h,←many]
      have mid : view true (forget (!false) (view (!false) (small.step (small.step (enc w φ c))))) =
          view true (small.step (small.step (enc w φ c))) := by
        funext x y
        exact Subtype.ext (cut true _).property
      rw [mid,many,show 2*(G/2-1) = G-2 by omega]
      change view true (iter small.step (G-2) (iter small.step 2 (enc w φ c))) = _
      rw [←iter_add,show 2+(G-2) = 21 * period (n+1) by omega,run]
      rfl
    refine ⟨w,G/2,fun z : Fin n => ψ z.castSucc,hw,pos,?_,?_⟩
    · apply Classical.byContradiction
      intro bad
      apply bad
      intro a b _
      exact hq _ _ (collision bridge bad a b)
    · intro c
      change iter _ _ (enc w ψ (normal c)) = enc w ψ (normal ((VN fn).step c))
      rw [prev,prev,many,even,←extend_normal,←run]
      change view false (iter small.step _ (iter small.step 1 _)) =
        view false (iter small.step 1 (iter small.step _ _))
      rw [←iter_add,←iter_add,Nat.add_comm]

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
