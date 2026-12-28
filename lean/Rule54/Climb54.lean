import Universal.Climb
import Universal.Rule54

/-! Rule 54 uses the same tower check as Rule 110. Only the truth table
tested against the outgoing symbol changes. -/
namespace CA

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
