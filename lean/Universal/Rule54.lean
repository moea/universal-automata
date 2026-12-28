import Universal.Rule110

/-! Rule 54 and its readout convention for arbitrary initial rows. -/
namespace CA

def local54 (l m r : Bool) := m ^^ (l || r)
def rule54 := rowStep local54
def RunsRule54With := RunsRowWith rule54

theorem RunsRule54With.exch {r : Rule} {W H G d : Nat} {s : Int} {p : Nat} {v : Bool}
    (h : RunsRule54With r W H G d s p v) : RunsRule54With r.exch W H G d s p (!v) :=
  RunsRowWith.exch h

end CA
