import DirectOccurrence
import BandOrbit

/-! The direct codes that can be cut to a single period.  Eleven use the
original one-tick encodings.  The other thirty-two use the tables in
`Band.casesList`, with one or two ticks per source step. -/
namespace CA.Weak.Occurrence

/-- Three source bits suffice for either subcolumn, even with a horizontal
shift at an intermediate tick. The caller chooses a source triple or the
all-zero triple according to which side of the cut is being read. -/
def bandView (c : Band.Code) (n : Nat) : View :=
  ⟨c.period, c.width, c.height, fun p u x y l m r j =>
    let patch : Config Bool := fun i k =>
      let d := i / c.width
      c.atPixel p ((x % c.period + d) % c.period).toNat
        (if d < 0 then l else if d > 0 then r else m)
        (i % c.width).toNat (k % c.height).toNat
    iter (Rule.ofNat n).ca.step u patch j (y % c.height)⟩

namespace Sparse
open Staggered

/-- The cut is the last included row. Rule 3156 uses all three source bits. -/
def seams : List (Nat × Staggered.Code × Nat) :=
  (Strip54.rules.take 8).map (fun n => (n, fromPeriodic ⟨5,2,7,2,7⟩, 3)) ++
  [(3164, fromPeriodic ⟨6,14,13,14,13⟩, 4),
   (931, fromPeriodic ⟨6,14,13,49,50⟩, 4),
   (3156, fromWindow ⟨[204,50,255,255,0], [204,50,255,255,0]⟩, 2)]

end Sparse
end CA.Weak.Occurrence
