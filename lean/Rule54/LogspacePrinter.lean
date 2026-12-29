import Observation

/-! Serializing a weak input in increasing spatial order. -/
namespace CA.Weak

/-- One copy of each period and the entire centre, all read left to right. -/
def Words.spatial (w : Words) : List Bool × List Bool × List Bool :=
  ((List.ofFn w.left).reverse, List.ofFn w.middle, List.ofFn w.right)

private def assemble (l m r : Nat) (a b c : List Bool) : Words :=
  ⟨l,m,r,fun i => a.getD i.val false,fun i => b.getD i.val false,fun i => c.getD i.val false⟩

/-- Read the three lists back. On an invalid empty tail this gives a
single zero bit. Both tails produced by spatial are nonempty. -/
def Words.restore (t : List Bool × List Bool × List Bool) : Words :=
  assemble (t.1.length-1) t.2.1.length (t.2.2.length-1) t.1.reverse t.2.1 t.2.2

theorem Words.restore_spatial (a : Words) : restore a.spatial = a := by
  have back {n : Nat} (f : Fin n → Bool) :
      (fun i : Fin n => (List.ofFn f).getD i.val false) = f := by
    funext i
    simp only [List.getD,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
  cases a
  simp only [restore,spatial,List.length_reverse,List.length_ofFn,List.reverse_reverse,
    Nat.add_sub_cancel]
  simp only [assemble,back]

end CA.Weak

namespace Detector.Loader

/-- Prefix each data bit by zero and terminate a word with one. -/
def field (xs : List Bool) := xs.flatMap (fun b => [false,b]) ++ [true]

def packet (t : List Bool × List Bool × List Bool) :=
  field t.1 ++ (field t.2.1 ++ field t.2.2)

private def takeField : List Bool → List Bool × List Bool
  | false :: b :: xs => let (a,r) := takeField xs; (b::a,r)
  | true :: xs => ([],xs)
  | _ => ([],[])

private theorem take_field (a b : List Bool) : takeField (field a ++ b) = (a,b) := by
  induction a with
  | nil => rfl
  | cons h a ih =>
    change ((h :: (takeField (field a ++ b)).1), (takeField (field a ++ b)).2) = _
    rw [ih]

def unpack (xs : List Bool) : List Bool × List Bool × List Bool :=
  let (a,ys) := takeField xs
  let (b,zs) := takeField ys
  (a,b,(takeField zs).1)

theorem unpack_packet (t : List Bool × List Bool × List Bool) : unpack (packet t) = t := by
  have endWord (a) : takeField (field a) = (a,[]) := by simpa using take_field a []
  simp only [unpack,packet,take_field,endWord]

end Detector.Loader
