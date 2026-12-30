import FastSeed

/-! Project each certified device to its literal list of cells before
building the encoder. The input computation then has no dependency
on classical choice, even through unused proof fields. -/
namespace CA.Gate.Node.System
open Assembly
def restCells : Kind → Sites
  | .fork => forkRest461
  | .veto => vetoRest461

theorem rest_eq (k : Kind) : restCells k=(gate k).rest := by cases k <;> rfl

def parts (i : Row.Index) : Sites :=
  if i.val=0 then pose (position (translate 1) 0 .fork) .eye
      (forkRest461 ++ pose (-26,-19) .eye H)
  else pose (Row.cell i).p .eye (restCells (Row.cell i).kind)

def panel : Scene := cover ((List.finRange Row.stationCount).map (fun i => draw (parts i)))

theorem panel_eq : panel=Row.static := by
  have h : parts=Row.initial := by
    funext i
    rw [parts,Row.initial,rest_eq]
  rw [panel,h]; rfl

def literal (w : Loader.Word) (x y : Int) : Bool :=
  panel x y || Start.load w x y || Start.clock x y || Fast.wires x y

theorem literal_eq (w : Loader.Word) : literal w=physical w := by
  rw [←pixel_eq]
  funext x y
  rw [literal,panel_eq]
  rfl

#print axioms literal
#print axioms literal_eq
end CA.Gate.Node.System
