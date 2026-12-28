import StaggeredCodes

/-! Read every bit of every direct code in Theorem F, in both phases. -/
namespace CA.Weak
open Detector

/-- The five direct families of Theorem F, in the order of their certificates. -/
def extra : List Nat :=
  Periodic.cert.map Prod.fst ++ Window.cert.map Prod.fst ++ Pairs.cert.map Prod.fst ++
    Staggered.cert.map Prod.fst ++ (Staggered.Double.cert.map Prod.fst)

end CA.Weak

namespace CA.Weak.Staggered
open Detector

/-- A one-bit column is the width-one table selecting the middle bit.
The two masks mark windows whose middle bit is zero and one respectively. -/
def fromPeriodic (t : Periodic.Tile) : Code :=
  let r (p : Bool) := (List.range t.h).map fun (y : Nat) =>
    (if Periodic.pixel t p false y then 51 else 0) +
    (if Periodic.pixel t p true y then 204 else 0)
  ⟨1,t.h,false,[r false],[r true]⟩

def fromWindow (t : Window.Code) : Code :=
  ⟨1,t.even.length,false,[t.even],[t.odd]⟩

def translated :=
  Periodic.cert.map (fun z => (z.1, fromPeriodic z.2)) ++
  Window.cert.map (fun z => (z.1, fromWindow z.2))

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all_good : ∀ z ∈ translated, good z.2 z.1 := by decide +kernel
theorem count : (translated ++ cert).length = 263 := by decide +kernel

/-- Every represented column has a decoder at either phase. -/
def readable (t : Code) : Prop :=
  ∀ p : Bool, ∀ i ∈ List.range t.w, ∃ y ∈ List.range t.h, ∃ b : Bool,
  ∀ l a r : Bool, pixel t p i y l a r = (a ^^ b)
instance (t : Code) : Decidable (readable t) := by unfold readable; infer_instance
theorem all_readable : ∀ z ∈ translated ++ cert, readable z.2 := by decide +kernel
theorem pair_read :
    ∀ z ∈ Double.cert, ∀ p : Bool, ∃ y ∈ List.range z.2.rows.length, ∃ b : Bool,
    ∀ a : Bool, Double.data z.2 p a y = (a ^^ b) := by decide +kernel

end

open Strip54

/-- Theorem F with every source bit locally readable at both phases.
    The height and polarity of the sample may depend on phase and column. -/
def Restores (r : Rule) (g : Nat) (E : Bool → (Int → Bool) → Config Bool) : Prop :=
  (g = 1 ∨ g = 2) ∧
  (∀ (p : Bool) (x : Int), ∃ (y : Int) (b : Bool), ∀ a,
    E p a (g*x) y = (a x ^^ b)) ∧
  (∀ p a, iter r.ca.step g (E p a) = E (!p) (step54 a))

def FullRead (r : Rule) : Prop := ∃ g E, Restores r g E

/-- A single encoding witnesses the observer and the full-row simulation. -/
def Certified (r : Rule) : Prop :=
  ∃ g E, QueueRealizes r (E false) ∧ Restores r g E

/-- One local table supplies both the detector reduction and a decoder
for every column, even away from the three probe positions. -/
theorem one_tick (z : Nat × Code) (hz : z ∈ translated ++ cert) :
    Certified (Rule.ofNat z.1) := by
  have h : good z.2 z.1 := by
    rcases List.mem_append.mp hz with h|h
    · exact all_good z h
    · exact valid z h
  refine ⟨1,paint z.2,realizes h,.inl rfl,?_,step h⟩
  intro p x
  have hw : (0:Int) < z.2.w := by exact_mod_cast h.1
  have lo := Int.emod_nonneg x (Int.ne_of_gt hw)
  have hi := Int.emod_lt_of_pos x hw
  obtain ⟨y,_,b,hb⟩ := all_readable z hz p (x % z.2.w).toNat (List.mem_range.mpr (by omega))
  refine ⟨y,b,fun a => ?_⟩
  simpa only [paint,pixel,show ((1 : Nat) : Int) = 1 by rfl,Int.one_mul,Int.toNat_of_nonneg lo,Int.emod_emod]
    using hb (a (x-1)) (a x) (a (x+1))

theorem read_pair (z : Nat × PairTile.Tile) (hz : z ∈ Pairs.cert) :
    Certified (Rule.ofNat z.1) := by
  have h := Pairs.valid z hz
  refine ⟨2,fun _ => PairTile.layout z.2,pair_realizes z hz,.inr rfl,?_,fun _ => Pairs.two h⟩
  intro _ x
  refine ⟨0,true,fun a => ?_⟩
  change PairTile.layout _ _ (2*x) 0 = _
  rw [PairTile.left,h.2.1]
  cases a x <;> rfl

theorem read_double (z : Nat × Double.Tile) (hz : z ∈ Double.cert) :
    Certified (Rule.ofNat z.1) := by
  refine ⟨2,Double.paint z.2,Double.realizes (Double.valid z hz),.inr rfl,?_, Double.two (Double.valid z hz)⟩
  intro p x
  obtain ⟨y,_,b,hb⟩ := pair_read z hz (Double.upper p x)
  refine ⟨y,b,fun a => ?_⟩
  change Double.paint _ _ _ (2*x) _ = _
  rw [Double.even,hb]

theorem Certified.exchange {r : Rule} (h : Certified r) : Certified r.exch := by
  obtain ⟨g,E,observes,hg,hread,hstep⟩ := h
  refine ⟨g,fun p a => neg (E p a),observes.exchange,hg,?_,fun p a => ?_⟩
  · intro p x
    obtain ⟨y,b,hb⟩ := hread p x
    refine ⟨y,!b,fun a => ?_⟩
    simp only [neg]
    rw [hb]
    cases a x <;> cases b <;> rfl
  · rw [Rule.iter_exch,hstep]

/-- Keep the original certificate order for the published lists. -/
private theorem original {n : Nat} (h : n ∈ extra) : Certified (Rule.ofNat n) := by
  simp only [extra,List.mem_append,List.mem_map] at h
  rcases h with (((⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩
  · apply one_tick (a.1,fromPeriodic a.2)
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩))))
  · apply one_tick (a.1,fromWindow a.2)
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))))
  · exact read_pair a ha
  · exact one_tick a (List.mem_append.mpr (.inr ha))
  · exact read_double a ha

/-- The full row and detector use the same encoding in both colours. -/
theorem certified {n : Nat} (h : n ∈ extra) :
    Certified (Rule.ofNat n) ∧ Certified (Rule.ofNat n).exch :=
  ⟨original h, (original h).exchange⟩

theorem Certified.both {r : Rule} (h : Certified r) : Universal r ∧ FullRead r := by
  obtain ⟨g,E,observes,restores⟩ := h
  exact ⟨observes.universal, g, E, restores⟩

theorem direct {n : Nat} (h : n ∈ extra) :
    Universal (Rule.ofNat n) ∧ FullRead (Rule.ofNat n) :=
  (certified h).1.both

theorem full_read {n : Nat} (h : n ∈ extra) :
    FullRead (Rule.ofNat n) ∧ FullRead (Rule.ofNat n).exch :=
  ⟨(direct h).2, (certified h).2.both.2⟩

end CA.Weak.Staggered
