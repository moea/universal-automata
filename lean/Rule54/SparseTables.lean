import SparseCheck
import SparseBandView

/-! Sparse patterns for the direct codes. The first column of each of the
eight selected blocks carries one probe. At most four more probes are needed.
The lists are witnesses only. The kernel checks their sizes, colours and
decoding implications, including the discarded phases and alignments. -/
namespace CA.Weak.Occurrence.Sparse
open Detector Detector.Unrestricted Staggered

/-- Often one can read a source bit, possibly complemented, in a row
determined just by the horizontal parity. -/
private def basis (even odd : Int) (invertEven invertOdd : Bool) : List Probe :=
  required.map fun i =>
    if i%2 = 0 then ⟨i,0,even,bit i ^^ invertEven⟩
    else ⟨i,0,odd,bit i ^^ invertOdd⟩

private def straight := basis 0 0 false false
private def inverted := basis 0 0 true true

/-- One witness per distinct one-tick table. The representative just
selects a pattern. The check below always uses the table itself. -/
private def oneTick (n : Nat) : List Probe :=
  if n ∈ [3164,931,3156] then ⟨lo,0,3,true⟩ :: straight
  else if n = 114 then ⟨4,0,0,false⟩ :: ⟨5,0,1,true⟩ :: straight
  else if n = 150 then ⟨4,0,0,false⟩ :: ⟨5,0,2,true⟩ :: straight
  else if n = 86 then ⟨4,0,0,false⟩ :: ⟨5,0,3,true⟩ :: straight
  else if n = 2614 then ⟨lo,0,1,true⟩ :: ⟨lo,0,2,false⟩ :: straight
  else if n = 1417 then ⟨lo,0,1,true⟩ :: ⟨lo,0,2,false⟩ :: ⟨4,0,0,false⟩ :: ⟨5,0,3,false⟩ :: straight
  else if n = 10 then basis 1 0 false false
  else if n = 42 then basis 2 0 false false
  else if n = 678 then ⟨lo,0,1,false⟩ :: basis 1 0 true false
  else if n = 2474 then ⟨lo,0,1,true⟩ :: basis 1 0 true false
  else if n ∈ [1368,1557] then basis 1 0 true false
  else if n = 642 then ⟨4,0,3,false⟩ :: ⟨5,0,3,true⟩ :: basis 3 0 false false
  else if n = 1841 then ⟨lo,0,1,false⟩ :: ⟨lo,0,3,false⟩ :: straight.tail
  else if n ∈ [599,1448] then
    ⟨lo,0,2,false⟩ :: ⟨lo,0,4,false⟩ :: ⟨4,0,0,true⟩ :: ⟨5,0,1,true⟩ :: (basis 0 0 true false).tail
  else if n ∈ [315,3780] then
    [⟨lo,0,1,false⟩,⟨lo,0,4,true⟩,⟨0,0,4,false⟩] ++
    required.map fun i => ⟨i,0,0,bit i ^^ decide (i%4 = 1 ∨ i%4 = 2)⟩
  else straight

def pairProbes (n : Nat) : List Probe :=
  if n ∈ [398,430,462,494] then ⟨lo,0,3,false⟩ :: inverted
  else if n ∈ [898,914,930,946] then ⟨lo,0,2,true⟩ :: inverted
  else ⟨lo,0,2,true⟩ :: ⟨lo,0,4,true⟩ :: inverted

def spacerProbes (n : Nat) : List Probe :=
  if n ∈ [1205,1269] then
    ⟨lo,0,1,true⟩ :: ⟨lo,0,5,true⟩ :: basis 2 0 false false
  else if n ∈ [1362,3410] then
    [⟨lo,0,1,false⟩,⟨lo,0,4,true⟩,⟨lo,1,1,false⟩,⟨lo,1,3,false⟩] ++ basis 4 0 true true
  else if n = 1194 then ⟨lo,0,1,false⟩ :: basis 6 0 false false
  else ⟨lo,0,3,true⟩ :: ⟨0,1,0,true⟩ :: basis 4 1 false false

/-- These coordinates lie in one band, with the cut at its last row.
Negative rows are essential for some witnesses. -/
def bandProbes (n : Nat) : List Probe :=
  if n = 3156 then ⟨lo,0,-2,true⟩ :: straight
  else if n ∈ [931,3164] then ⟨lo,0,-1,false⟩ :: straight
  else if n ∈ [678,679,2726] then ⟨lo,0,-1,true⟩ :: basis 1 0 true false
  else if n ∈ [2442,2474,2506] then ⟨lo,0,-1,false⟩ :: basis 1 0 true false
  else if n ∈ [1368,1369,3416,1557,1589,1621] then basis 1 0 true false
  else if n ∈ [1841,2254] then ⟨lo,0,-1,true⟩ :: basis 0 0 true false
  else if n ∈ [398,430,462,494] then
    ⟨lo,0,-4,true⟩ :: ⟨lo,0,-1,false⟩ :: basis (-2) (-2) true true
  else if n ∈ [902,934,966,998] then ⟨lo,0,-1,true⟩ :: ⟨lo,0,3,true⟩ :: inverted
  else if n ∈ [1205,1269] then ⟨lo,0,-2,false⟩ :: basis 2 0 false false
  else straight

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def distinct := ((translated ++ cert).map Prod.snd).eraseDups
private def firstHost (s : Staggered.Code) : Nat :=
  (((translated ++ cert).find? (fun z => s == z.2)).map Prod.fst).getD 0

def singleProbes (s : Staggered.Code) := oneTick (firstHost s)

private theorem covered : ∀ z ∈ translated ++ cert, z.2 ∈ distinct := by decide +kernel

private theorem checked : ∀ s ∈ distinct, valid (single s) none (singleProbes s) := by
  decide +kernel

theorem singles : ∀ z ∈ translated ++ cert, valid (single z.2) none (singleProbes z.2) :=
  fun z hz => checked z.2 (covered z hz)

theorem pairs : ∀ z ∈ Pairs.cert, valid (pair z.2 z.1) none (pairProbes z.1) := by
  decide +kernel

theorem spacers : ∀ z ∈ Double.cert, valid (spacer z.2 z.1) none (spacerProbes z.1) := by
  decide +kernel

theorem oldBands : ∀ z ∈ seams, valid (single z.2.1) (some z.2.2) (bandProbes z.1) := by
  decide +kernel

theorem newBands : ∀ c ∈ Band.casesList, ∀ n ∈ c.hosts,
    valid (bandView c n) (some c.cut) (bandProbes n) := by decide +kernel

end
end CA.Weak.Occurrence.Sparse
