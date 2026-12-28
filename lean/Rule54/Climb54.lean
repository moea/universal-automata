import Universal.Climb

/-! Rule 54 uses the same tower check as Rule 110. Only the truth table
tested against the outgoing symbol changes. -/
namespace CA

def local54 (l m r : Bool) := m ^^ (l || r)
def rule54 := rowStep local54
def RunsRule54With := RunsRowWith rule54

theorem RunsRule54With.exch {r : Rule} {W H G d : Nat} {s : Int} {p : Nat} {v : Bool}
    (h : RunsRule54With r W H G d s p v) : RunsRule54With r.exch W H G d s p (!v) :=
  RunsRowWith.exch h

def Tower.block54Ok (T : Tower) := T.checkBlock local54

/-- The finite checks of every cap and block imply the simulation for arbitrary inputs. -/
theorem runs54_of_tower (r : Rule) (T : Tower) (r0 : r.born 0 = false)
    (hb : T.b.ok = true) (hn : T.near = true)
    (h1 : (rowsOver T.first T.K).all (T.capOk r) = true)
    (h2 : (rowsOver T.first T.K).all (T.block54Ok r) = true)
    (h3 : (rowsOver T.later T.K).all (T.block54Ok r) = true) :
    RunsRule54With r T.b.W T.b.H T.G T.d T.s T.px T.v :=
  Tower.Valid.runs (f := local54) ⟨r0, hb, hn, h1, h2, h3⟩

end CA
