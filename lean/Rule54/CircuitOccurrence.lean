import ShortDetector
import TowerTransfer
import Universal.Stripe81

/-! Guarded readout for arbitrary mixed patterns in Rule 54 circuits. The guards
are specified in local coordinates in the block immediately above the data.
They are part of the pattern, never a restriction on the observation grid. -/
namespace CA.Weak.CircuitOccurrence
open Detector.Unrestricted

structure Chart where
  W : Nat
  H : Nat
  G : Nat
  d : Nat
  px : Nat
  P : Nat
  s : Int
  v : Bool
  guards : List (Nat × Nat × Bool)

/-- The first mask allows variation along a block row. The other masks
allow one colour at a site, regardless of which row contains it. -/
structure Masks where
  dynamic : Nat → Nat → Nat → Prop
  possible : Nat → Nat → Nat → Bool → Prop

/-- A finite test over all phases and all relative translations. -/
def Aligned (c : Chart) (m : Masks) : Prop :=
  ∀ q : Nat, q < c.P → ∀ dx dy : Nat, dx < c.W → dy < c.H →
    m.dynamic q ((dx+c.px)%c.W) ((dy+(c.H-1))%c.H) →
    (∀ g ∈ c.guards, m.possible q ((dx+g.1)%c.W) ((dy+g.2.1)%c.H) g.2.2) →
    q=0 ∧ dx=0 ∧ dy=0

/-- The candidate pattern at an arbitrary origin. Its eight data probes
are the reversed Rule 54 samples. All other probes are fixed guards. -/
def Chart.hit (c : Chart) (r : Rule) (u : Config Bool) : Prop :=
  ∃ (t : Nat) (X Y : Int),
    Short.Hit (fun δ => c.v ^^ iter r.ca.step t u
      (X+c.px-c.W*δ) (Y+↑(c.H-1))) 0 ∧
    ∀ g ∈ c.guards, iter r.ca.step t u (X+g.1) (Y+g.2.1-c.H) = g.2.2

/-- Colour exchange complements both the data polarity and every guard. -/
def Chart.flip (c : Chart) : Chart :=
  { c with v := !c.v, guards := c.guards.map fun g => (g.1,g.2.1,!g.2.2) }

theorem Chart.flip_hit (c : Chart) (r : Rule) (u : Config Bool) :
    c.flip.hit r.exch (neg u) ↔ c.hit r u := by
  have cancel (a b : Bool) : ((!a) ^^ (!b)) = (a ^^ b) := by
    cases a <;> cases b <;> decide
  have eq (a b : Bool) : (!a) = (!b) ↔ a = b := by
    cases a <;> cases b <;> decide
  simp only [Chart.hit,Chart.flip,Rule.iter_exch,neg,cancel,List.forall_mem_map,eq]

/-- Facts about a single layer of tiles at a single time. The last
two fields prescribe samples at the designated read time. At other
times in phase zero, the readout may go quiet or remain active. -/
structure Layer (c : Chart) (m : Masks) (a : Rule54.Row) (t : Nat) (j : Int)
    (b : Int → Nat → Nat → Bool) : Prop where
  possible : ∀ x y, x < c.W → y < c.H →
    ∀ i, m.possible (t%c.P) x y (b i x y)
  varies : ∀ x y, x < c.W → y < c.H →
    ∀ i l, b i x y ≠ b l x y → m.dynamic (t%c.P) x y
  sample : t%c.P = 0 →
    (∃ v, ∀ i, b i c.px (c.H-1) = v) ∨
    (j ≤ 0 ∧ ∀ i, b i c.px (c.H-1) =
      (c.v ^^ Rule54.steps (-j).toNat a (c.s*(-j).toNat-i)))
  read : ∀ k : Nat, t = c.G*k+c.d → j = -(k:Int) →
    ∀ i, b i c.px (c.H-1) = (c.v ^^ Rule54.steps k a (c.s*k-i))
  idle : ∀ k : Nat, t = c.G*k+c.d → j = -(k:Int)-1 →
    ∀ i, ∀ g ∈ c.guards, b i g.1 g.2.1 = g.2.2

def tiles (c : Chart) (u : Config Bool) (j i : Int) (x y : Nat) : Bool :=
  u (c.W*i+x) (c.H*j+y)

structure Model (c : Chart) (m : Masks) (r : Rule)
    (E : Rule54.Row → Config Bool) : Prop where
  width : 0 < c.W
  height : 0 < c.H
  phases : 0 < c.P
  layers : ∀ a t j, Layer c m a t j (tiles c (iter r.ca.step t (E a)) j)

/-- A finite source query contains witnesses of both colours. Distinct
offsets are needed only when counting the actual sites of the observer. -/
def Mixed (l : List (Int × Bool)) : Prop :=
  ∃ i j : Int, (i,false) ∈ l ∧ (j,true) ∈ l

def Occurs (l : List (Int × Bool)) (a : Rule54.Row) : Prop :=
  ∃ (k : Nat) (z : Int), ∀ p ∈ l, Rule54.steps k a (z+p.1) = p.2

def PlaneOccurs (l : List (Int × Int × Bool)) (r : Rule) (u : Config Bool) : Prop :=
  ∃ (t : Nat) (X Y : Int), ∀ p ∈ l, iter r.ca.step t u (X+p.1) (Y+p.2.1) = p.2.2

namespace Chart

/-- Decode the whole line through the candidate origin, including sites
that the observer does not inspect. -/
def readout (c : Chart) (u : Config Bool) (X Y : Int) : Rule54.Row :=
  fun δ => c.v ^^ u (X+c.px-c.W*δ) (Y+↑(c.H-1))

def guarded (c : Chart) (u : Config Bool) (X Y : Int) : Prop :=
  ∀ g ∈ c.guards, u (X+g.1) (Y+g.2.1-c.H) = g.2.2

/-- Every query uses exactly the same guards in the block above. -/
def probes (c : Chart) (l : List (Int × Bool)) : List (Int × Int × Bool) :=
  (l.map fun p => ((c.px:Int)-c.W*p.1,((c.H-1:Nat):Int),c.v ^^ p.2)) ++
  (c.guards.map fun g => ((g.1:Int),(g.2.1:Int)-c.H,g.2.2))

def GuardsValid (c : Chart) : Prop :=
  (∀ g ∈ c.guards, g.1 < c.W ∧ g.2.1 < c.H) ∧
  (c.guards.map fun g => (g.1,g.2.1)).Nodup

theorem probes_length (c : Chart) (l : List (Int × Bool)) :
    (c.probes l).length = l.length + c.guards.length := by
  simp [probes]

/-- Reversal preserves distinct offsets because the width is positive.
The guards have negative heights and the data have nonnegative height. -/
theorem probes_nodup (c : Chart) (hw : 0 < c.W) (hg : c.GuardsValid)
    (l : List (Int × Bool)) (hl : (l.map Prod.fst).Nodup) :
    ((c.probes l).map fun p => (p.1,p.2.1)).Nodup := by
  simp only [probes,List.map_append,List.nodup_append,List.map_map,List.forall_mem_map,
    Function.comp_apply]
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.pairwise_map.mp hl)
    intro p q ne eq
    exact ne (Int.eq_of_mul_eq_mul_left (show (c.W:Int) ≠ 0 by omega)
      ((Int.sub_right_inj (c.px:Int)).mp (congrArg Prod.fst eq)))
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.pairwise_map.mp hg.2)
    intro g h ne eq
    apply ne
    apply Prod.ext
    · exact Int.ofNat_inj.mp (congrArg Prod.fst eq)
    · exact Int.ofNat_inj.mp ((Int.sub_left_inj (c.H:Int)).mp (congrArg Prod.snd eq))
  · intro p _ g h eq
    have := (hg.1 g h).2
    have : ((c.H-1:Nat):Int) = (g.2.1:Int)-c.H := congrArg Prod.snd eq
    omega

theorem probes_iff (c : Chart) (l : List (Int × Bool)) (r : Rule) (u : Config Bool) :
    PlaneOccurs (c.probes l) r u ↔ ∃ (t : Nat) (X Y : Int),
      (∀ p ∈ l, c.readout (iter r.ca.step t u) X Y p.1 = p.2) ∧
      c.guarded (iter r.ca.step t u) X Y := by
  have cancel (v a b : Bool) : (v ^^ a) = b ↔ a = (v ^^ b) := by
    cases v <;> cases a <;> cases b <;> decide
  simp only [PlaneOccurs,probes,List.forall_mem_append,List.forall_mem_map,
    readout,guarded,cancel,Int.add_sub_assoc]

theorem short_iff_probes (c : Chart) (r : Rule) (u : Config Bool) :
    c.hit r u ↔ PlaneOccurs (c.probes Short.probes) r u := by
  simp only [hit,probes_iff,readout,guarded,Short.hit_iff,Int.zero_add]

theorem flip_guardsValid (c : Chart) (h : c.GuardsValid) : c.flip.GuardsValid := by
  simpa only [GuardsValid,flip,List.forall_mem_map,List.map_map,Function.comp_def] using h

theorem flip_readout (c : Chart) (u : Config Bool) (X Y : Int) :
    c.flip.readout (neg u) X Y = c.readout u X Y := by
  funext δ
  simp only [readout,flip,neg,Bool.not_xor_not]

theorem flip_guarded (c : Chart) (u : Config Bool) (X Y : Int) :
    c.flip.guarded (neg u) X Y ↔ c.guarded u X Y := by
  have eq (a b : Bool) : (!a) = (!b) ↔ a = b := by
    cases a <;> cases b <;> decide
  simp only [guarded,flip,neg,List.forall_mem_map,eq]

theorem flip_probes_iff (c : Chart) (l : List (Int × Bool)) (r : Rule) (u : Config Bool) :
    PlaneOccurs (c.flip.probes l) r.exch (neg u) ↔ PlaneOccurs (c.probes l) r u := by
  simp only [probes_iff,Rule.iter_exch,flip_readout,flip_guarded]

end Chart

/-- At a scheduled read every source row is displayed with the guards.
Conversely a guarded nonconstant line identifies a whole source row,
with a single generation and origin for all integer offsets. -/
structure GuardedRows (c : Chart) (r : Rule) (E : Rule54.Row → Config Bool) : Prop where
  show_row (a : Rule54.Row) (k : Nat) (z : Int) :
    let u := iter r.ca.step (c.G*k+c.d) (E a)
    let X := (c.W:Int)*(c.s*k-z)
    let Y := (c.H:Int)*(-(k:Int))
    c.readout u X Y = (fun δ => Rule54.steps k a (z+δ)) ∧ c.guarded u X Y
  recover_row (a : Rule54.Row) (t : Nat) (X Y : Int)
    (guards : c.guarded (iter r.ca.step t (E a)) X Y)
    (diff : ∃ i j, c.readout (iter r.ca.step t (E a)) X Y i ≠
      c.readout (iter r.ca.step t (E a)) X Y j) :
    t % c.P = 0 ∧ ∃ (k : Nat) (z : Int), X = (c.W:Int)*(c.s*k-z) ∧
      Y = (c.H:Int)*(-(k:Int)) ∧
      c.readout (iter r.ca.step t (E a)) X Y = (fun δ => Rule54.steps k a (z+δ))

private theorem partition (X : Int) {w : Nat} (hw : 0 < w) :
    ∃ d : Nat, d < w ∧ (d = 0 → X = (w:Int)*(X/w)) ∧
      ∀ o : Nat, ∃ i : Int, X+o = w*i+↑((d+o)%w) := by
  have h := Int.emod_nonneg X (show (w:Int) ≠ 0 by omega)
  have h' := Int.emod_lt_of_pos X (show 0 < (w:Int) by omega)
  refine ⟨(X%w).toNat,by omega,fun e => ?_,fun o => ⟨(X+o)/w,?_⟩⟩
  · have := Int.ediv_add_emod X w
    omega
  · rw [Int.natCast_emod,Int.natCast_add,Int.toNat_of_nonneg h,
        Int.emod_add_emod,Int.ediv_add_emod]

private theorem unxor (u v : Bool) : (u ^^ (u ^^ v)) = v := by
  cases u <;> cases v <;> rfl

private theorem line (c : Chart) (u : Config Bool)
    {X Y i j : Int} {x y : Nat} (hx : X+c.px = c.W*i+x) (hy : Y+↑(c.H-1) = c.H*j+y)
    (δ : Int) :
    u (X+c.px-c.W*δ) (Y+↑(c.H-1)) = tiles c u j (i-δ) x y := by
  rw [hx,hy,tiles,Int.mul_sub]
  congr 1
  omega

private theorem above (c : Chart) (u : Config Bool) (g : Nat × Nat × Bool)
    {X Y i j : Int} {x y : Nat} (hx : X+g.1 = c.W*i+x) (hy : Y+g.2.1 = c.H*j+y) :
    u (X+g.1) (Y+g.2.1-c.H) = tiles c u (j-1) i x y := by
  rw [hx,hy,tiles,Int.mul_sub,Int.mul_one]
  congr 1
  omega

variable {c : Chart} {m : Masks} {r : Rule} {E : Rule54.Row → Config Bool}

theorem show_row (v : Model c m r E) (a : Rule54.Row) (k : Nat) (z : Int) :
    let u := iter r.ca.step (c.G*k+c.d) (E a)
    let X := (c.W:Int)*(c.s*k-z)
    let Y := (c.H:Int)*(-(k:Int))
    c.readout u X Y = (fun δ => Rule54.steps k a (z+δ)) ∧ c.guarded u X Y := by
  let i := c.s*k-z
  let j := -(k:Int)
  let t := c.G*k+c.d
  let u := iter r.ca.step t (E a)
  constructor
  · have read := (v.layers a t j).read k rfl rfl
    funext δ
    change (c.v ^^ u (c.W*i+c.px-c.W*δ) (c.H*j+↑(c.H-1))) = _
    rw [line c u (i:=i) (j:=j) (x:=c.px) (y:=c.H-1) rfl rfl,read,unxor]
    dsimp only [i]
    congr 1
    omega
  · intro g hg
    rw [above c (iter r.ca.step t (E a)) g (i:=i) (j:=j) (x:=g.1) (y:=g.2.1) rfl rfl]
    exact (v.layers a t (j-1)).idle k rfl rfl i g hg

theorem recover_row (v : Model c m r E) (ok : Aligned c m)
    (a : Rule54.Row) (t : Nat) (X Y : Int)
    (guards : c.guarded (iter r.ca.step t (E a)) X Y)
    (diff : ∃ i j, c.readout (iter r.ca.step t (E a)) X Y i ≠
      c.readout (iter r.ca.step t (E a)) X Y j) :
    t % c.P = 0 ∧ ∃ (k : Nat) (z : Int), X = (c.W:Int)*(c.s*k-z) ∧
      Y = (c.H:Int)*(-(k:Int)) ∧
      c.readout (iter r.ca.step t (E a)) X Y = (fun δ => Rule54.steps k a (z+δ)) := by
  obtain ⟨p,q,diff⟩ := diff
  let u := iter r.ca.step t (E a)
  obtain ⟨dx,hx,bx,sx⟩ := partition X v.width
  obtain ⟨dy,hy,by',sy⟩ := partition Y v.height
  have phase := Nat.mod_lt t v.phases
  obtain ⟨clock,ax,ay⟩ : t%c.P=0 ∧ dx=0 ∧ dy=0 := by
    apply ok _ phase _ _ hx hy
    · obtain ⟨i,ex⟩ := sx c.px
      obtain ⟨j,ey⟩ := sy (c.H-1)
      apply (v.layers a t j).varies _ _ (Nat.mod_lt _ v.width) (Nat.mod_lt _ v.height)
        (i-p) (i-q)
      intro e
      exact diff (congrArg (c.v ^^ ·)
        ((line c u ex ey p).trans (e.trans (line c u ex ey q).symm)))
    · intro g hg
      obtain ⟨i,ex⟩ := sx g.1
      obtain ⟨j,ey⟩ := sy g.2.1
      rw [← guards g hg,above c (iter r.ca.step t (E a)) g ex ey]
      exact (v.layers a t (j-1)).possible _ _ (Nat.mod_lt _ v.width)
        (Nat.mod_lt _ v.height) i
  let i := X/(c.W:Int)
  let j := Y/(c.H:Int)
  have e := line c u (X:=X) (Y:=Y) (i:=i) (j:=j) (x:=c.px) (y:=c.H-1)
    (congrArg (· + (c.px:Int)) (bx ax)) (congrArg (· + ((c.H-1:Nat):Int)) (by' ay))
  rcases (v.layers a t j).sample clock with ⟨b,quiet⟩|⟨hj,read⟩
  · exact False.elim (diff (congrArg (c.v ^^ ·)
      (((e p).trans (quiet _)).trans ((e q).trans (quiet _)).symm)))
  · let k := (-j).toNat
    refine ⟨clock,k,c.s*k-i,?_,?_,?_⟩
    · rw [show c.s*k-(c.s*k-i) = i by omega]
      exact bx ax
    · rw [show -(k:Int) = j by dsimp [k]; omega]
      exact by' ay
    · funext δ
      change (c.v ^^ u (X+c.px-c.W*δ) (Y+↑(c.H-1))) = _
      rw [e,read,unxor]
      dsimp only [k]
      congr 1
      omega

theorem guarded_rows (v : Model c m r E) (ok : Aligned c m) : GuardedRows c r E :=
  ⟨show_row v,recover_row v ok⟩

theorem GuardedRows.flip (h : GuardedRows c r E) :
    GuardedRows c.flip r.exch (fun a => neg (E a)) := by
  constructor
  · intro a k z
    simpa only [Rule.iter_exch,Chart.flip_readout,Chart.flip_guarded] using h.show_row a k z
  · intro a t X Y
    simp only [Rule.iter_exch,Chart.flip_readout,Chart.flip_guarded]
    exact h.recover_row a t X Y

theorem GuardedRows.transfer_mixed (h : GuardedRows c r E)
    (l : List (Int × Bool)) (mixed : Mixed l) (a : Rule54.Row) :
    Occurs l a ↔ PlaneOccurs (c.probes l) r (E a) := by
  rw [Chart.probes_iff]
  constructor
  · rintro ⟨k,z,source⟩
    obtain ⟨read,guards⟩ := h.show_row a k z
    refine ⟨_,_,_,?_,guards⟩
    rw [read]
    exact source
  · rintro ⟨t,X,Y,data,guards⟩
    obtain ⟨i,j,hi,hj⟩ := mixed
    obtain ⟨_,k,z,_,_,read⟩ := h.recover_row a t X Y guards ⟨i,j,by
      change c.readout _ _ _ (i,false).1 ≠ c.readout _ _ _ (j,true).1
      rw [data _ hi,data _ hj]
      exact Bool.false_ne_true⟩
    rw [read] at data
    exact ⟨k,z,data⟩

theorem transfer_mixed (v : Model c m r E) (ok : Aligned c m)
    (l : List (Int × Bool)) (mixed : Mixed l) (a : Rule54.Row) :
    Occurs l a ↔ PlaneOccurs (c.probes l) r (E a) :=
  (guarded_rows v ok).transfer_mixed l mixed a

/-- The eight-site detector is one mixed query, so it requires no extra
argument about the host time or the alignment of the probes. -/
theorem transfer (v : Model c m r E) (ok : Aligned c m) (a : Rule54.Row) :
    (∃ (k : Nat) (z : Int), Short.Hit (Rule54.steps k a) z) ↔ c.hit r (E a) := by
  have mixed : Mixed Short.probes := ⟨12,0,by decide,by decide⟩
  rw [Chart.short_iff_probes,← transfer_mixed v ok _ mixed]
  simp only [Occurs,Short.hit_iff]

/-- The same finite observer works for every compiler input. -/
theorem halting (v : Model c m r E) (ok : Aligned c m) (z : Instance) :
    z.halts ↔ c.hit r (E (queueWords
      (Detector.input z.machine (z.state,z.tape))).read) := by
  rw [← transfer v ok,queue_read,Detector.compiled,Detector.same_cycle]
  simp only [Short.hit_iff]
  exact Short.eight z.machine (z.state,z.tape)

/-! ## From finite pictures to layer facts -/

abbrev Tile := Nat → Nat → Bool

/-- The mask tests for one family of tiles at one local clock. A row
cannot mix blocks with caps or exterior sites. -/
structure Frame (c : Chart) (m : Masks) (q : Nat) {α : Type}
    (use : α → Prop) (draw : α → Tile) : Prop where
  possible : ∀ x y, x < c.W → y < c.H → ∀ p, use p → m.possible q x y (draw p x y)
  varies : ∀ x y, x < c.W → y < c.H → ∀ p p', use p → use p' →
    draw p x y ≠ draw p' x y → m.dynamic q x y

private def Same (c : Chart) (b d : Tile) : Prop :=
  ∀ x y, x < c.W → y < c.H → b x y = d x y

section Rows
variable {α : Type} {use : α → Prop} {draw : α → Tile} {t : Nat}
  {a : Rule54.Row} {j : Int} {b : Int → Tile}

private theorem inactive (f : Frame c m (t%c.P) use draw)
    (hj : 0 < j) (px : c.px < c.W) (hh : 0 < c.H)
    (row : ∀ i, ∃ p, use p ∧ Same c (b i) (draw p))
    (zero : t%c.P = 0 → ∀ p, use p → draw p c.px (c.H-1) = false) :
    Layer c m a t j b := by
  constructor
  · intro x y hx hy i
    obtain ⟨p,h,e⟩ := row i
    rw [e x y hx hy]
    exact f.possible x y hx hy p h
  · intro x y hx hy i l neq
    obtain ⟨p,h,e⟩ := row i
    obtain ⟨p',h',e'⟩ := row l
    rw [e x y hx hy,e' x y hx hy] at neq
    exact f.varies x y hx hy p p' h h' neq
  · intro q
    refine .inl ⟨false,fun i => ?_⟩
    obtain ⟨p,h,e⟩ := row i
    exact (e _ _ px (by omega)).trans (zero q p h)
  · intro k _ h
    omega
  · intro k _ h
    omega

private theorem active (f : Frame c m (t%c.P) use draw) (input : α → Bool)
    (on : Bool) (hj : j ≤ 0) (px : c.px < c.W) (hh : 0 < c.H)
    (bounds : ∀ g ∈ c.guards, g.1 < c.W ∧ g.2.1 < c.H)
    (row : ∀ i, ∃ p, use p ∧ Same c (b i) (draw p) ∧
      (on = true → input p = Rule54.steps (-j).toNat a (c.s*(-j).toNat-i)))
    (sample : t%c.P = 0 → ∀ p, use p →
      draw p c.px (c.H-1) = (c.v ^^ (on && input p)))
    (now : t = c.G*(-j).toNat+c.d → t%c.P = 0 ∧ on = true)
    (next : ∀ k : Nat, t = c.G*k+c.d → j = -(k:Int)-1 →
      ∀ p, use p → ∀ g ∈ c.guards, draw p g.1 g.2.1 = g.2.2) :
    Layer c m a t j b := by
  have exactRead (q : t%c.P = 0) (u : on = true) (i : Int) :
      b i c.px (c.H-1) = (c.v ^^ Rule54.steps (-j).toNat a (c.s*(-j).toNat-i)) := by
    obtain ⟨p,h,e,d⟩ := row i
    rw [e _ _ px (by omega),sample q p h,u,Bool.true_and,d u]
  constructor
  · intro x y hx hy i
    obtain ⟨p,h,e,_⟩ := row i
    rw [e x y hx hy]
    exact f.possible x y hx hy p h
  · intro x y hx hy i l neq
    obtain ⟨p,h,e,_⟩ := row i
    obtain ⟨p',h',e',_⟩ := row l
    rw [e x y hx hy,e' x y hx hy] at neq
    exact f.varies x y hx hy p p' h h' neq
  · intro q
    cases u : on with
    | true => exact .inr ⟨hj,exactRead q u⟩
    | false =>
      refine .inl ⟨c.v,fun i => ?_⟩
      obtain ⟨p,h,e,_⟩ := row i
      rw [e _ _ px (by omega),sample q p h,u,Bool.false_and,Bool.xor_false]
  · intro k ht jk i
    have e : (-j).toNat = k := by omega
    obtain ⟨q,u⟩ := now (by rw [e,ht])
    rw [exactRead q u,e]
  · intro k ht jk i g hg
    obtain ⟨p,h,e,_⟩ := row i
    exact (e _ _ (bounds g hg).1 (bounds g hg).2).trans (next k ht jk p h g hg)
end Rows

theorem atTile {W H : Nat} (ev : Int → Int → Nat → Int → Int → Bool)
    {x y : Nat} (hx : x < W) (hy : y < H) (i j : Int) (t : Nat) :
    whole W H ev t (W*i+x) (H*j+y) = ev i j t x y := by
  have a := (Int.ediv_emod_unique (a:=(W:Int)*i+x) (r:=x) (q:=i)
    (show (0:Int) < W by omega)).2 ⟨by omega,by omega,by omega⟩
  have b := (Int.ediv_emod_unique (a:=(H:Int)*j+y) (r:=y) (q:=j)
    (show (0:Int) < H by omega)).2 ⟨by omega,by omega,by omega⟩
  rw [whole,a.1,a.2,b.1,b.2]

/-! ## Wire towers

The original tower certificate gives assembly and the projected symbol in
each column. The extra hypotheses inspect only the enumerated neighbourhoods
and clocks 0 through L+1. The readout may pulse briefly (452 and 1476). -/

namespace Wire
variable (T : Tower) (g : List (Nat × Nat × Bool))

def chart : Chart := ⟨T.b.W,T.b.H,T.G,T.d,T.px,1,T.s,T.v,g⟩

def block (r : Rule) (n : Nat) (w : Row) : Tile :=
  fun x y => T.b.cell (T.b.state r (T.seams w) (T.start w) n) x y

def cap (r : Rule) (n : Nat) (w : Row) : Tile :=
  fun x y => T.b.cell (T.b.state r (T.capSeams w) (T.capStart w) n) x y

def first (w : Row) := w ∈ rowsOver T.first T.K
def allowed (w : Row) := first T w ∨ w ∈ rowsOver T.later T.K

structure Checks (m : Masks) (r : Rule) (on : Nat → Bool) : Prop where
  early : T.d < T.G
  ready : on T.d = true
  bounds : ∀ h ∈ g, h.1 < T.b.W ∧ h.2.1 < T.b.H
  rest : ∀ w, allowed T w → ∀ h ∈ g, block T r 0 w h.1 h.2.1 = h.2.2
  outside : ∀ x y, x < T.b.W → y < T.b.H → m.possible 0 x y false
  blocks : ∀ n, n < T.L+2 → Frame (chart T g) m 0 (allowed T) (block T r n)
  caps : ∀ n, n < T.L+2 → Frame (chart T g) m 0 (first T) (cap T r n)
  signal : ∀ n, n < T.L+2 → ∀ w, allowed T w →
    block T r n w T.px (T.b.H-1) = (T.v ^^ (on n && (w 0 != 0)))
  quiet : ∀ n, n < T.L+2 → ∀ w, first T w → cap T r n w T.px (T.b.H-1) = false

def clock (n : Nat) : Nat := if n < T.L then n else T.L + (n-T.L)%2

private theorem bound (n : Nat) : clock T n < T.L+2 := by
  unfold clock
  split <;> omega

private theorem reduce (n : Nat) (s : Nat → Nat)
    (period : ∀ j, s (T.L+j+2) = s (T.L+j)) : s n = s (clock T n) := by
  by_cases h : n < T.L+2
  · rw [show clock T n = n by unfold clock; split <;> omega]
  · have e := period (n-T.L-2)
    rw [show T.L+(n-T.L-2)+2=n by omega,show T.L+(n-T.L-2)=n-2 by omega] at e
    rw [e,reduce (n-2) s period,show clock T (n-2) = clock T n by
      unfold clock; split <;> split <;> omega]
termination_by n
decreasing_by omega

variable {T g}

private theorem shortBlock (v : T.Valid r local54) {w : Row}
    (h : T.checkBlock local54 r w = true) (n : Nat) :
    block T r n w = block T r (clock T n) w := by
  have hGL := v.parameters.1
  simp only [Tower.checkBlock,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨o1,o2⟩,o3⟩,o4⟩,_⟩,_⟩,_⟩,_⟩,settles⟩ := h
  unfold block
  rw [reduce T n (T.b.state r (T.seams w) (T.start w))]
  intro j
  have p := T.b.settles_period r (T.seams w) (T.start w) T.L 0 ?_ settles j
  · rwa [Nat.zero_add] at p
  · intro k hk
    rw [Nat.zero_add] at hk ⊢
    exact ⟨Film.at_over _ o1 k hk,Film.at_over _ o2 k hk,
      Film.at_over _ o3 (k-T.G) (by omega),Film.at_over _ o4 k hk⟩

private theorem shortCap {w : Row} (h : T.capOk r w = true) (n : Nat) :
    cap T r n w = cap T r (clock T n) w := by
  simp only [Tower.capOk,Bool.and_eq_true] at h
  obtain ⟨⟨⟨o1,o2⟩,o3⟩,settles⟩ := h
  unfold cap
  rw [reduce T n (T.b.state r (T.capSeams w) (T.capStart w))]
  intro j
  have p := T.b.settles_period r (T.capSeams w) (T.capStart w) T.L 0 ?_ settles j
  · rwa [Nat.zero_add] at p
  · intro k hk
    rw [Nat.zero_add] at hk ⊢
    exact ⟨Film.at_over _ o1 k hk,Film.at_over _ o2 k hk,Film.at_over _ o3 k hk,rfl⟩

/-- Agreement on the dependency list fixes every pixel at every clock,
including those on the seams. -/
theorem localPictures (v : T.Valid r local54) {w p : Row}
    (e : ∀ i, i ∈ T.K → p i = w i) :
    p 0 = w 0 ∧
      (∀ n, block T r n w = block T r n p) ∧ ∀ n, cap T r n w = cap T r n p := by
  have hn := v.near
  simp only [Tower.near,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    beq_iff_eq] at hn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨z,_⟩,_⟩,_⟩,tV⟩,tC⟩,tN⟩,tD⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hn
  have ez := e 0 z
  have ed := T.D.congr p w (fun i hi => by rw [tD i hi]; exact ez)
  have eu := T.D.congr (T.up p) (T.up w) (fun i hi => by
    rw [tD i hi,Tower.up,Tower.up,Row.shift_zero,Row.shift_zero]
    exact T.N.congr _ _ (fun j hj => e j (tN j hj)))
  have eb : T.seams p = T.seams w := by
    rw [Tower.seams,Tower.seams,
      T.V.congr p w (fun i hi => e i (tV i hi).1),
      T.V.congr (p.shift 1) (w.shift 1) (fun i hi => e _ (tV i hi).2),ed,eu]
  have ec : T.capSeams p = T.capSeams w := by
    rw [Tower.capSeams,Tower.capSeams,
      T.C.congr p w (fun i hi => e i (tC i hi).1),
      T.C.congr (p.shift 1) (w.shift 1) (fun i hi => e _ (tC i hi).2),ed]
  refine ⟨ez,fun n => ?_,fun n => ?_⟩
  · unfold block Tower.start; rw [eb]
  · unfold cap Tower.capStart; rw [ec,ez]

/-- Restrict a possibly infinite row to a representative in the original
enumeration. Both the incoming bit and the complete pictures agree. -/
private theorem restrict (v : T.Valid r local54) {w : Row}
    {A : List Nat} (hw : ∀ i, w i ∈ A) :
    ∃ p ∈ rowsOver A T.K, p 0 = w 0 ∧
      (∀ n, block T r n w = block T r n p) ∧ ∀ n, cap T r n w = cap T r n p := by
  obtain ⟨p,hp,e⟩ := rows_over_all A w hw T.K
  exact ⟨p,hp,localPictures v e⟩

theorem symbols (v : T.Valid r local54) (a : Rule54.Row) (i : Int) :
    (a (-i)).toNat ∈ T.first := by
  obtain ⟨_,_,_,f0,f1⟩ := v.parameters
  cases a (-i) <;> assumption

private theorem source (v : T.Valid r local54) (a : Rule54.Row) (k : Nat) (i : Int) :
    let w := (T.gen (fun j => (a (-j)).toNat) k).shift i
    ∃ p, allowed T p ∧ (∀ n, block T r n w = block T r (clock T n) p) ∧
      (p 0 != 0) = Rule54.steps k a (T.s*k-i) := by
  let u : Row := fun j => (a (-j)).toNat
  let w := (T.gen u k).shift i
  have ok := v.checked_rows.2 u (symbols v a)
  have h : (∀ j, w j ∈ T.first) ∨ (∀ j, w j ∈ T.later) := by
    cases k with
    | zero => exact .inl fun j => symbols v a _
    | succ n => exact .inr fun j => (v.block_sound _ (ok n (i+j))).2.2.1
  obtain ⟨p,hp,e,b⟩ : ∃ p, allowed T p ∧ p 0 = w 0 ∧ ∀ n, block T r n w = block T r n p := by
    rcases h with h|h
    · obtain ⟨p,hp,e,b,_⟩ := restrict v h
      exact ⟨p,.inl hp,e,b⟩
    · obtain ⟨p,hp,e,b,_⟩ := restrict v h
      exact ⟨p,.inr hp,e,b⟩
  refine ⟨p,hp,fun n => (shortBlock v (ok k i) n).trans (b _),?_⟩
  rw [e,show w 0 = T.gen u k i by simp only [w,Row.shift,Int.add_zero]]
  exact (v.bits a k i).trans (congrFun (Detector.same k a) _)

/-- The orbit decomposition of the existing wire certificate supplies all
unbounded layer facts from the extra finite tests. -/
theorem model (v : T.Valid r local54) {on : Nat → Bool} (h : Checks T g m r on) :
    Model (chart T g) m r T.plane := by
  obtain ⟨hw,hh⟩ := CA.Shape.ok_pos v.shape
  obtain ⟨gl,_,hp,_,_⟩ := v.parameters
  have early := h.early
  refine ⟨hw,hh,by exact Nat.zero_lt_one,?_⟩
  intro a t j
  let u : Row := fun j => (a (-j)).toNat
  let b := tiles (chart T g) (iter r.ca.step t (T.plane a)) j
  have eq (i : Int) {x y : Nat} (hx : x < T.b.W) (hy : y < T.b.H) :
      b i x y = T.ev r u i j t x y := by
    dsimp only [b,tiles,chart]
    rw [v.assembly,atTile _ hx hy]
  have phase : t%(chart T g).P = 0 := Nat.mod_one _
  change Layer (chart T g) m a t j b
  rcases (show j ≤ 0 ∨ j=1 ∨ 1<j by omega) with live | seed | dead
  · let k := (-j).toNat
    let n := clock T (t-T.G*k)
    have hf := h.blocks n (bound T _)
    rw [← phase] at hf
    apply active hf
      (fun w => w 0 != 0) (on n) live hp hh h.bounds
    · intro i
      obtain ⟨p,hp,e,d⟩ := source v a k i
      refine ⟨p,hp,?_,fun _ => d⟩
      intro x y hx hy
      rw [eq i hx hy,Tower.ev,if_pos live]
      exact congrFun (congrFun (e (t-T.G*k)) x) y
    · exact fun _ => h.signal n (bound T _)
    · intro ht
      change t = T.G*k+T.d at ht
      have ne : n = T.d := by
        dsimp only [n,clock]
        split <;> omega
      exact ⟨phase,ne.symm ▸ h.ready⟩
    · intro l ht hj
      change t = T.G*l+T.d at ht
      have ke : k = l+1 := by dsimp only [k]; omega
      have ne : n = 0 := by
        dsimp only [n,clock]
        rw [ke,Nat.mul_succ]
        split <;> omega
      rw [ne]
      exact h.rest
  · have hf := h.caps (clock T t) (bound T t)
    rw [← phase] at hf
    apply inactive hf (by omega) hp hh
    · intro i
      obtain ⟨p,hp,_,_,e⟩ := restrict v (w:=u.shift i) (fun l => symbols v a (i+l))
      refine ⟨p,hp,?_⟩
      intro x y hx hy
      rw [eq i hx hy,Tower.ev,if_neg (by omega),if_pos seed]
      have hcap := v.checked_rows.1 (u.shift i) (fun l => symbols v a (i+l))
      exact congrFun (congrFun ((shortCap hcap t).trans (e _)) x) y
    · exact fun _ => h.quiet _ (bound T t)
  · have hf : Frame (chart T g) m (t%(chart T g).P) (fun _ : Unit => True)
        (fun _ _ _ => false) := by
      rw [phase]
      exact ⟨fun x y hx hy _ _ => h.outside x y hx hy,fun _ _ _ _ _ _ _ _ e => (e rfl).elim⟩
    apply inactive hf (by omega) hp hh _ (fun _ _ _ => rfl)
    intro i
    refine ⟨(),trivial,?_⟩
    intro x y hx hy
    rw [eq i hx hy,Tower.ev,if_neg (by omega),if_neg (by omega)]

end Wire

/-! ## The two-phase stripe of rule 81

A negative local clock uses the idle block. For every other clock the
original trace is periodic after tick 528 with period six. Both reductions
preserve parity since the generation time is even. -/

namespace Stripe81
open CA.Stripe

def chart (g : List (Nat × Nat × Bool)) : Chart := ⟨64,128,516,4,19,2,0,false,g⟩

def plane (a : Rule54.Row) : Config Bool :=
  fun x y => picture (valid .r54) (a (-(x/64))) (x%64) y

def block (n : Nat) (p : Bool × Bool × Bool) : Tile :=
  fun x y => box.cell (state .r54 (.block p.1 p.2.1 p.2.2) n) x y

def cap (n : Nat) (p : Bool) : Tile :=
  fun x y => box.cell (state .r54 (.cap p) n) x y

def exterior (n : Nat) (_ : Unit) : Tile :=
  fun x y => box.cell (state .r54 .blank n) x y

structure Checks (g : List (Nat × Nat × Bool)) (m : Masks) : Prop where
  bounds : ∀ h ∈ g, h.1 < 64 ∧ h.2.1 < 128
  rest : ∀ p, ∀ h ∈ g, block 0 p h.1 h.2.1 = h.2.2
  blocks : ∀ n, n < 534 → Frame (chart g) m (n%2) (fun _ => True) (block n)
  caps : ∀ n, n < 534 → Frame (chart g) m (n%2) (fun _ => True) (cap n)
  blank : ∀ n, n < 534 → Frame (chart g) m (n%2) (fun _ => True) (exterior n)
  signal : ∀ n, n < 534 → n%2 = 0 → ∀ p,
    block n p 19 127 = (decide (4 ≤ n) && p.2.1)
  quiet : ∀ n, n < 534 → n%2 = 0 → ∀ p, cap n p 19 127 = false
  dark : ∀ n, n < 534 → n%2 = 0 → exterior n () 19 127 = false

private theorem clock (j : Int) (t : Nat) :
    index (phase j t) < 534 ∧ index (phase j t)%2 = t%2 := by
  unfold index phase
  split <;> split <;> try split
  all_goals omega

theorem model {g : List (Nat × Nat × Bool)} (h : Checks g m) :
    Model (chart g) m host plane := by
  refine ⟨by simp [chart],by simp [chart],by simp [chart],?_⟩
  intro a t j
  let b := tiles (chart g) (iter host.ca.step t (plane a)) j
  have eq (i : Int) {x y : Nat} (hx : x < 64) (hy : y < 128) :
      b i x y = view .r54 (tile local54 a i j) (phase j t) x y := by
    have init : plane a = whole 64 128 (ev (valid .r54) a) 0 := begins _ _
    dsimp only [b,tiles,chart,host]
    rw [init,(tiling (valid .r54) a t).whole_eq _ (Nat.le_refl _)]
    exact atTile (ev (valid .r54) a) hx hy i j t
  let n := index (phase j t)
  obtain ⟨hn,eqn⟩ := clock j t
  change Layer (chart g) m a t j b
  rcases (show j ≤ 0 ∨ j=1 ∨ 1<j by omega) with live | seed | dead
  · have hf := h.blocks n hn
    rw [show n%2 = t%(chart g).P from eqn] at hf
    apply active hf (fun p => p.2.1) (decide (4 ≤ n)) live (by simp [chart]) (by simp [chart]) h.bounds
    · intro i
      let f := iter CA.rule54 (-j).toNat a
      by_cases pre : phase j t < 0
      · refine ⟨(false,false,false),trivial,?_,?_⟩
        · intro x y hx hy
          rw [eq i hx hy,view,CA.Stripe.word,tag,if_pos pre]
          rfl
        · intro u
          have : 4 ≤ n := of_decide_eq_true u
          dsimp only [n,index] at this
          rw [if_pos pre] at this
          omega
      · refine ⟨(f (-i-1),f (-i),f (-i+1)),trivial,?_,?_⟩
        · intro x y hx hy
          rw [eq i hx hy,view,CA.Stripe.word,tag,if_neg pre,tile,if_pos live]
          rfl
        · intro _
          simp only [chart,Int.zero_mul,Int.zero_sub]
          exact congrFun (Detector.same _ a) _
    · intro q p _
      change t%2=0 at q
      simpa only [chart,Bool.false_xor] using h.signal n hn (eqn.trans q) p
    · intro ht
      change t=516*(-j).toNat+4 at ht
      have e : phase j t = 4 := by rw [phase,if_pos live]; omega
      change t%2=0 ∧ decide (4 ≤ index (phase j t)) = true
      rw [e]
      exact ⟨by omega,by decide⟩
    · intro k ht hj
      change t=516*k+4 at ht
      have e : phase j t = -512 := by rw [phase,if_pos live]; omega
      have en : n = 0 := by dsimp only [n]; rw [e]; decide
      rw [en]
      exact fun p _ => h.rest p
  · have hf := h.caps n hn
    rw [show n%2=t%(chart g).P from eqn] at hf
    apply inactive hf (by omega) (by simp [chart]) (by simp [chart])
    · intro i
      refine ⟨a (-i),trivial,?_⟩
      intro x y hx hy
      have h0 : ¬ phase j t < 0 := by rw [phase,if_neg (by omega)]; omega
      rw [eq i hx hy,view,CA.Stripe.word,tag,if_neg h0,tile,if_neg (by omega),if_pos seed]
      rfl
    · exact fun q p _ => h.quiet n hn (eqn.trans q) p
  · have hf := h.blank n hn
    rw [show n%2=t%(chart g).P from eqn] at hf
    apply inactive hf (by omega) (by simp [chart]) (by simp [chart])
    · intro i
      refine ⟨(),trivial,?_⟩
      intro x y hx hy
      have h0 : ¬ phase j t < 0 := by rw [phase,if_neg (by omega)]; omega
      rw [eq i hx hy,view,CA.Stripe.word,tag,if_neg h0,tile,if_neg (by omega),if_neg (by omega)]
      rfl
    · exact fun q _ _ => h.dark n hn (eqn.trans q)

end Stripe81
end CA.Weak.CircuitOccurrence
