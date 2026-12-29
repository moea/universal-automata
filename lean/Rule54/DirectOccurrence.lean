import DirectOccurrenceCheck

/-! A fixed rectangular pattern on a planar orbit, with no restriction
on its position or observation time. The reduction takes an arbitrary
Rule 54 row. In particular, one may use the three finite words of the
queue compiler via CA.Weak.queue_read. -/
namespace CA.Weak.Occurrence
open Detector Strip54 Staggered

/-- A rectangle of blocks, g physical columns per block. Only colours
in the specified ranges matter. The offsets start at g*lo. -/
structure Pattern where
  g : Nat
  h : Nat
  lo : Int
  hi : Int
  color : Int → Nat → Nat → Bool

def Pattern.hit (p : Pattern) (mask : Int → Prop) (r : Rule) (c : Config Bool) : Prop :=
  ∃ (t : Nat) (X Y : Int), ∀ i : Int, p.lo ≤ i → i ≤ p.hi → mask i →
    ∀ j ∈ List.range p.g, ∀ k ∈ List.range p.h,
      iter r.ca.step t c (X + p.g*i + j) (Y+k) = p.color i j k

/-- The stamp and pattern are fixed before the input. A genuine crossing
has a known phase and one cell of padding on both sides. In the converse
direction there are no phase or position assumptions, and the source
test need only recognise the selected positions in the unpadded interval.
The same table works for any subset containing offsets four and five. -/
def Transfers (w : Int → Bool) (lo hi : Int) (r : Rule) : Prop :=
  ∃ (s : Stamp) (p : Pattern), p.g * p.h ≤ 24 ∧
    ∀ (mask : Int → Prop), mask 4 → mask 5 → ∀ (a : Int → Bool) (P : Prop),
    (P → ∃ (t : Nat) (X : Int), ∀ i : Int, lo-1 ≤ i → i ≤ hi+1 →
      Rule54.steps (4*t) a (4*X+i) = w i) →
    (∀ (t : Nat) (X : Int), (∀ i : Int, lo ≤ i → i ≤ hi → mask i →
      Rule54.steps t a (X+i) = w i) → P) →
    (P ↔ p.hit mask r (s.paint a))

theorem Transfers.exchange {w lo hi r} (h : Transfers w lo hi r) :
    Transfers w lo hi r.exch := by
  obtain ⟨s,p,bound,h⟩ := h
  refine ⟨s.flip,{p with color := fun i j k => !(p.color i j k)},bound,?_⟩
  intro mask four five a P complete sound
  have e : s.flip.paint a = neg (s.paint a) := rfl
  have flip (b c : Bool) : (!b) = (!c) ↔ b = c := by cases b <;> cases c <;> decide
  simpa only [Pattern.hit,e,Rule.iter_exch,neg,flip] using h mask four five a P complete sound

namespace View

/-- A view describes every physical time and every horizontal shift.
The horizontal assignment period divides four, so a genuine source
match at a multiple of four uses the intended column assignment. -/
structure Models (v : View) (r : Rule) (E : Bool → Rule54.Row → Config Bool) : Prop where
  horizontal : 0 < v.w
  divides : (v.w : Int) ∣ 4
  width : 0 < v.g
  height : 0 < v.h
  advance : ∀ p a, iter r.ca.step v.g (E p a) = E (!p) (step54 a)
  read : ∀ p a (u d j : Nat), u < v.g → d < v.g → j < v.g → ∀ (x y : Int),
    iter r.ca.step u (E p a) (v.g*x + ↑(d+j)) y =
      v.cell p u x y (a (x-1)) (a x) (a (x+1)) (d+j)
  period : ∀ p u x y l a b j,
    v.cell p u (x%v.w) (y%v.h) l a b j = v.cell p u x y l a b j

variable {v : View} {r : Rule} {E : Bool → Rule54.Row → Config Bool}

theorem reduce (x : Int) {w : Nat} (h : 0 < w) :
    (x % w).toNat ∈ List.range w ∧ ((x % w).toNat : Int) = x % w := by
  have hw : 0 < (w : Int) := by omega
  have lo := Int.emod_nonneg x (show (w : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos x hw
  exact ⟨List.mem_range.mpr (by omega),Int.toNat_of_nonneg lo⟩

theorem Models.eq_cell (m : v.Models r E) (p u) {x y i j : Int}
    (hx : x%v.w = i%v.w) (hy : y%v.h = j%v.h) (l a b c) :
    v.cell p u x y l a b c = v.cell p u i j l a b c := by
  rw [← m.period p u x y, hx, hy, m.period]

/-- Both full-plane and spliced encodings advance by one source step
whenever the host has taken g physical steps. -/
theorem rounds_of_advance
    (advance : ∀ p a, iter r.ca.step v.g (E p a) = E (!p) (step54 a))
    (a : Rule54.Row) (t : Nat) :
    iter r.ca.step (v.g*t) (E false a) = E (t%2 == 1) (Rule54.steps t a) := by
  rw [← same]
  induction t with
  | zero => rw [Nat.mul_zero]; rfl
  | succ t ih =>
    rw [Nat.mul_succ,iter_add,ih,advance,iter_add step54]
    have e : ((t+1)%2 == 1) = (!(t%2 == 1)) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [e]
    rfl

theorem Models.rounds (m : v.Models r E) (a : Rule54.Row) (t : Nat) :
    iter r.ca.step (v.g*t) (E false a) = E (t%2 == 1) (Rule54.steps t a) :=
  rounds_of_advance (v := v) (r := r) m.advance a t

def rectangle (v : View) (w : Int → Bool) (lo hi : Int) : Pattern :=
  ⟨v.g,v.h,lo,hi,fun i j k => v.cell false 0 i k (w (i-1)) (w i) (w (i+1)) j⟩

variable {w a : Rule54.Row} {lo hi : Int}

variable {mask : Int → Prop}

private theorem forward (m : v.Models r E) (t : Nat) (X : Int)
    (e : ∀ i : Int, lo-1 ≤ i → i ≤ hi+1 → Rule54.steps (4*t) a (4*X+i) = w i) :
    (v.rectangle w lo hi).hit mask r (E false a) := by
  refine ⟨v.g*(4*t),v.g*(4*X),0,?_⟩
  intro i li ri _ j hj k _
  change lo ≤ i at li
  change i ≤ hi at ri
  change iter r.ca.step _ _ (v.g*(4*X) + v.g*i + j) (0+k) =
    v.cell false 0 i k (w (i-1)) (w i) (w (i+1)) j
  rw [m.rounds, show ((4*t)%2 == 1) = false by simp; omega, ← Int.mul_add, Int.zero_add]
  have h := m.read false (Rule54.steps (4*t) a) 0 0 j m.width m.width
    (List.mem_range.mp hj) (4*X+i) k
  simp only [Nat.zero_add,iter,Int.add_assoc,Int.add_sub_assoc] at h
  rw [h,e _ (by omega) (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega)]
  apply m.eq_cell _ _ _ rfl
  have hd : (v.w:Int) ∣ 4*X := by
    obtain ⟨q,hq⟩ := m.divides
    exact ⟨q*X,by rw [hq,Int.mul_assoc]⟩
  rw [Int.add_emod,Int.emod_eq_zero_of_dvd hd,Int.zero_add,Int.emod_emod]

/-- The offset of a candidate match has a quotient and a residue even
for negative coordinates. At most the first three source bits are
needed to interpret either of its two physical columns. -/
private theorem backward (m : v.Models r E) (ok : v.valid)
    (hlo : lo ≤ 4) (hhi : 5 ≤ hi)
    (frontBits : (w 3,w 4,w 5,w 6) = (false,false,true,true))
    (fourth : mask 4) (fifth : mask 5)
    (hit : (v.rectangle w lo hi).hit mask r (E false a)) :
    ∃ (t : Nat) (X : Int), ∀ i : Int, lo ≤ i → i ≤ hi → mask i → Rule54.steps t a (X+i) = w i := by
  obtain ⟨T,U,Y,h⟩ := hit
  let t := T / v.g
  let u := T % v.g
  let X := U / v.g
  let d := (U % v.g).toNat
  let x := (X % v.w).toNat
  let y := (Y % v.h).toNat
  let p := (t%2 == 1)
  let row := Rule54.steps t a
  have ht : T = v.g*t+u := by exact (Nat.div_add_mod T v.g).symm
  have hu : u < v.g := Nat.mod_lt _ m.width
  obtain ⟨hd,ed⟩ := reduce U m.width
  obtain ⟨hx,ex⟩ := reduce X m.horizontal
  obtain ⟨hy,ey⟩ := reduce Y m.height
  have eU : U = v.g*X+d := by
    unfold d X
    rw [ed,Int.ediv_add_emod]
  have matched (i : Int) (li : lo ≤ i) (ri : i ≤ hi) (selected : mask i) :
      v.agrees p u d x y i (w (i-1)) (w i) (w (i+1))
        (row (X+i-1)) (row (X+i)) (row (X+i+1)) := by
    intro j hj k hk
    have q := h i li ri selected j hj k hk
    change iter r.ca.step T _ (U + v.g*i+j) (Y+k) =
      v.cell false 0 i k (w (i-1)) (w i) (w (i+1)) j at q
    rw [ht,iter_add,m.rounds,eU,
        show (v.g:Int)*X+d+v.g*i+j = v.g*(X+i)+↑(d+j) by rw [Int.mul_add,Int.natCast_add]; omega,
        m.read _ _ _ _ _ hu (List.mem_range.mp hd) (List.mem_range.mp hj)] at q
    refine q.symm.trans (m.eq_cell p u ?_ ?_ _ _ _ _)
    · unfold x; rw [ex,Int.emod_add_emod]
    · unfold y; rw [ey,Int.emod_add_emod]
  have frontOK : v.front p u d x y := by
    have four := matched 4 hlo (by omega) fourth
    have five := matched 5 (by omega) hhi fifth
    simp only [Prod.mk.injEq] at frontBits
    obtain ⟨a3,a4,a5,a6⟩ := frontBits
    rw [show (4:Int)-1 = 3 by decide,show (4:Int)+1 = 5 by decide,a3,a4,a5] at four
    rw [show (5:Int)-1 = 4 by decide,show (5:Int)+1 = 6 by decide,a4,a5,a6,
        show X+5-1 = X+4 by omega] at five
    rw [show X+4+1 = X+5 by omega] at four
    exact ⟨_,_,⟨_,four⟩,⟨_,five⟩⟩
  have decode := ok.2 p u (List.mem_range.mpr hu) d hd x hx y hy frontOK
  refine ⟨t,X,?_⟩
  intro i li ri selected
  obtain ⟨hi,ei⟩ := reduce i m.horizontal
  have e := matched i li ri selected
  apply Decidable.byContradiction
  intro neq
  have bad : row (X+i) = !(w i) := by
    change row (X+i) ≠ w i at neq
    revert neq
    cases row (X+i) <;> cases w i <;> decide
  apply decode _ hi (w (i-1)) (w i) (w (i+1)) (row (X+i-1)) (row (X+i+1))
  intro j hj k hk
  have z := e j hj k hk
  rw [bad] at z
  rw [ei]
  refine (m.eq_cell _ _ ?_ rfl _ _ _ _).trans (z.trans (m.eq_cell _ _ ?_ rfl _ _ _ _))
  · rw [Int.emod_emod]
  · rw [Int.add_emod_emod]

theorem transfer (m : v.Models r E) (ok : v.valid)
    (q : QueueRealizes r (E false))
    (hlo : lo ≤ 4) (hhi : 5 ≤ hi)
    (frontBits : (w 3,w 4,w 5,w 6) = (false,false,true,true)) :
    Transfers w lo hi r := by
  obtain ⟨s,_,layout,_⟩ := q
  refine ⟨s,v.rectangle w lo hi,ok.1,?_⟩
  intro mask four five row P complete sound
  rw [layout]
  constructor
  · intro hp
    obtain ⟨t,X,h⟩ := complete hp
    exact forward m t X h
  · intro h
    obtain ⟨t,X,h⟩ := backward m ok hlo hhi frontBits four five h
    exact sound t X h

end View

theorem single_models {s : Staggered.Code} {n : Nat} (h : good s n)
    (div : (s.w : Int) ∣ 4) :
    (single s).Models (Rule.ofNat n) (paint s) := by
  refine ⟨h.1,div,show 0 < (1:Nat) by decide, h.2.1, fun p a => step h p a, ?_, ?_⟩
  · intro p a u d j hu hd hj x y
    change u < 1 at hu
    change d < 1 at hd
    change j < 1 at hj
    rw [show u=0 by omega,show d=0 by omega,show j=0 by omega]
    simp [single,iter,paint]
  · intro p u x y l a b j
    simp only [single,pixel,Int.emod_emod]

theorem pair_models {s : PairTile.Tile} {n : Nat} (h : Pairs.good s n) :
    (pair s n).Models (Rule.ofNat n) (fun _ => PairTile.layout s) := by
  refine ⟨show 0 < (1:Nat) by decide,show (1:Int) ∣ 4 by decide,
    show 0 < (2:Nat) by decide,h.1,fun _ a => Pairs.two h a,?_,?_⟩
  · intro p a u d j hu hd hj x y
    change u < 2 at hu
    change d < 2 at hd
    change j < 2 at hj
    have hcol : d+j=0 ∨ d+j=1 ∨ d+j=2 := by omega
    rcases show u=0 ∨ u=1 by omega with rfl|rfl <;>
      rcases hcol with e|e|e <;> rw [e] <;>
      simp only [pair,iter,Int.natCast_zero,Int.add_zero,Int.natCast_one,show ((2:Nat):Int) = 2 by rfl,
        show 2*x+2 = 2*(x+1) by omega,PairTile.odd_left,PairTile.odd_right,PairTile.left,
        PairTile.right,Int.add_sub_cancel] <;> rfl
  · intro p u x y l a b j
    simp only [pair,PairTile.half,PairTile.pix,Int.emod_emod,Int.emod_add_emod,Int.emod_sub_emod]

theorem spacer_models {s : Double.Tile} {n : Nat} (h : Double.good s n) :
    (spacer s n).Models (Rule.ofNat n) (Double.paint s) := by
  refine ⟨show 0 < (2:Nat) by decide,show (2:Int) ∣ 4 by decide,
    show 0 < (2:Nat) by decide,h.1,Double.two h,?_,?_⟩
  · intro p a u d j hu hd hj x y
    change u < 2 at hu
    change d < 2 at hd
    change j < 2 at hj
    have hcol : d+j=0 ∨ d+j=1 ∨ d+j=2 := by omega
    rcases show u=0 ∨ u=1 by omega with rfl|rfl <;>
      rcases hcol with e|e|e <;> rw [e] <;>
      simp only [spacer,iter,Int.natCast_zero,Int.add_zero,Int.natCast_one,show ((2:Nat):Int) = 2 by rfl,
        show 2*x+2 = 2*(x+1) by omega,Double.first_even,Double.first_odd,Double.even,Double.odd,
        Double.next] <;> rfl
  · intro p u x y l a b j
    have parity : Double.upper p (x%((2:Nat):Int)) = Double.upper p x := by
      simp only [Double.upper,show ((2:Nat):Int) = 2 by rfl,Int.emod_emod]
    simp only [spacer,parity,Double.first,Double.between,Double.data,Double.spacer,
      Int.emod_emod,Int.emod_add_emod,Int.emod_sub_emod]


variable {w : Rule54.Row} {lo hi : Int}

private theorem transfer_single
    (hlo : lo ≤ 4) (hhi : 5 ≤ hi)
    (front : (w 3,w 4,w 5,w 6) = (false,false,true,true))
    {z : Nat × Staggered.Code} (hz : z ∈ translated ++ cert) :
    Transfers w lo hi (Rule.ofNat z.1) := by
  obtain ⟨div,ok⟩ := singles z hz
  have h : good z.2 z.1 := by
    rcases List.mem_append.mp hz with h|h
    · exact all_good z h
    · exact valid z h
  exact View.transfer (single_models h div) ok (realizes h) hlo hhi front

private theorem representative
    (hlo : lo ≤ 4) (hhi : 5 ≤ hi)
    (front : (w 3,w 4,w 5,w 6) = (false,false,true,true))
    {n : Nat} (hn : n ∈ extra) : Transfers w lo hi (Rule.ofNat n) := by
  simp only [extra,List.mem_append,List.mem_map] at hn
  rcases hn with (((⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩
  · apply transfer_single hlo hhi front (z:=(a.1,fromPeriodic a.2))
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩))))
  · apply transfer_single hlo hhi front (z:=(a.1,fromWindow a.2))
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))))
  · exact View.transfer (pair_models (Pairs.valid a ha)) (pairs a ha)
      (pair_realizes a ha) hlo hhi front
  · exact transfer_single hlo hhi front (z:=a) (List.mem_append.mpr (.inr ha))
  · have h := Double.valid a ha
    exact View.transfer (spacer_models h) (spacers a ha) (Double.realizes h) hlo hhi front

/-- All 296 direct encodings and their exchanges transfer unrestricted
occurrence under the two Rule 54 hypotheses in Transfers. Each host
receives one finite pattern that is independent of the input. -/
theorem direct (hlo : lo ≤ 4) (hhi : 5 ≤ hi)
    (front : (w 3,w 4,w 5,w 6) = (false,false,true,true))
    {n : Nat} (hn : n ∈ extra) :
    Transfers w lo hi (Rule.ofNat n) ∧ Transfers w lo hi (Rule.ofNat n).exch :=
  let h := representative hlo hhi front hn
  ⟨h,h.exchange⟩

end CA.Weak.Occurrence
