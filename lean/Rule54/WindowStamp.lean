import QueueTransfer
import Band

/-! Finite tables for starts with an optional horizontal band.
The same table paints the exterior on the all-zero source, retaining
its horizontal and vertical phases. -/
namespace CA.Weak
open Detector

structure WindowStamp where
  s : Stamp
  interval : Option (Int × Int)

namespace WindowStamp

def paint (w : WindowStamp) (a : Rule54.Row) : Config Bool :=
  match w.interval with
  | none => w.s.paint a
  | some (lo,hi) => Band.splice lo hi (w.s.paint a) (w.s.paint (fun _ => false))

def start (w : WindowStamp) (z : Instance) : Config Bool :=
  w.paint (queueWords (input z.machine (z.state,z.tape))).read

def flip (w : WindowStamp) : WindowStamp := {w with s := w.s.flip}

theorem flip_paint (w : WindowStamp) (a : Rule54.Row) : w.flip.paint a = neg (w.paint a) := by
  unfold paint flip
  cases w.interval with
  | none => rfl
  | some i =>
    funext x y
    simp only [Band.splice,neg,Stamp.paint,Stamp.flip]
    split <;> rfl

end WindowStamp

namespace Occurrence.Sparse

/-- A literal list of coloured offsets. No restriction on the time or origin. -/
def Reads (r : Rule) (f : Rule54.Row → Config Bool) : Prop :=
  ∃ l : List (Int × Int × Bool), l.length ≤ 12 ∧ ∀ z : Instance,
    z.halts ↔ ∃ (k : Nat) (X Y : Int), ∀ p ∈ l,
      iter r.ca.step k (f (queueWords (input z.machine (z.state,z.tape))).read)
        (X+p.1) (Y+p.2.1) = p.2.2

theorem Reads.exchange {r : Rule} {w : WindowStamp} (h : Reads r w.paint) :
    Reads r.exch w.flip.paint := by
  obtain ⟨l,len,f⟩ := h
  refine ⟨l.map (fun p => (p.1,p.2.1,!p.2.2)),by simpa using len,fun z => ?_⟩
  have flip_iff (b d : Bool) : (!b) = (!d) ↔ b = d := by cases b <;> cases d <;> decide
  simp only [WindowStamp.flip_paint,List.forall_mem_map,Rule.iter_exch,neg,flip_iff]
  exact f z

end Occurrence.Sparse
end CA.Weak
