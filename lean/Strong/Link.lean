import Lean.Elab.Command
import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.ReplaceExpr

/-! Link the kernel proof of a finite-start installation into a shared environment.
Only the modules particular to the chosen installation are read from disk. Host-independent
definitions, including the machine and cellular automaton semantics, come from imports. -/
namespace StrongLink
open Lean

private abbrev Constants := Std.HashMap Name ConstantInfo

private def readPrivate (dir : System.FilePath) (modules : Array Name) : IO Constants := do
  let mut table : Constants := {}
  for m in modules do
    let file := dir / (m.toString ++ ".olean")
    let (data, _) ← readModuleData file
    for c in data.constants do
      -- Lean emits equational theorems on demand in more than one module.
      if let some prev := table[c.name]? then
        match prev, c with
        | .thmInfo a, .thmInfo b =>
          if a.toConstantVal == b.toConstantVal && a.all == b.all then continue
        | _, _ => pure ()
        throw <| IO.userError s!"Conflicting declaration {c.name} in {file}"
      table := table.insert c.name c
  return table

/-- Include every member of a mutual inductive block, even if the proof mentions
only one of its constructors. Stop at declarations already in the shared imports. -/
private def closure (base : Environment) (src : Constants) (roots : Array Name) :
    IO Constants := do
  let mut seen : Constants := {}
  let mut todo := roots
  for r in roots do
    unless src.contains r && !base.contains r do
      throw <| IO.userError s!"Expected a private root {r}"
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || base.contains n then continue
    let some c := src[n]? | throw <| IO.userError s!"Missing private dependency {n}"
    if c.isUnsafe || c.isPartial then
      throw <| IO.userError s!"Unsafe or partial dependency {n}"
    match c with
    | .axiomInfo _ | .quotInfo _ => throw <| IO.userError s!"Unexpected primitive {n}"
    | .inductInfo i => todo := todo ++ i.all.toArray
    | _ => pure ()
    seen := seen.insert n c
    for dep in c.getUsedConstantsAsSet do
      todo := todo.push dep
  return seen

/-- Projections carry the name of the inductive in addition to their argument.
Use the cached expression traversal so large shared proof terms stay shared. -/
private partial def renameExpr (f : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => some (.const (f n) ls)
    | .proj n i a => some (.proj (f n) i (renameExpr f a))
    | _ => none

private def renameInfo (f : Name → Name) (c : ConstantInfo) : ConstantInfo :=
  let e := renameExpr f
  let v := { c.toConstantVal with name := f c.name, type := e c.type }
  match c with
  | .defnInfo d => .defnInfo { d with toConstantVal := v, value := e d.value, all := d.all.map f }
  | .thmInfo d => .thmInfo { d with toConstantVal := v, value := e d.value, all := d.all.map f }
  | .opaqueInfo d => .opaqueInfo { d with toConstantVal := v, value := e d.value, all := d.all.map f }
  | .inductInfo d => .inductInfo { d with toConstantVal := v, ctors := d.ctors.map f, all := d.all.map f }
  | .ctorInfo d => .ctorInfo { d with toConstantVal := v, induct := f d.induct }
  | .recInfo d => .recInfo { d with
      toConstantVal := v
      all := d.all.map f
      rules := d.rules.map fun r => { r with ctor := f r.ctor, rhs := e r.rhs } }
  | .axiomInfo _ | .quotInfo _ => unreachable!

/-- Recheck the selected proof closure under a fresh namespace using Lean's kernel.
No imported declaration or environment extension is copied into the destination. -/
def replay (path : String) (modules : Array Name) (ns : Name) (roots : Array Name) :
    Elab.Command.CommandElabM Unit := do
  if roots.isEmpty || ns.isAnonymous then throwError "Missing roots or namespace"
  let env ← getEnv
  let src ← readPrivate path modules
  let needed ← closure env src roots
  let rename (n : Name) := if needed.contains n then ns ++ n else n
  let mut renamed : Constants := {}
  for (n, c) in needed do
    let target := rename n
    if env.contains target || renamed.contains target then throwError "Collision at {target}"
    renamed := renamed.insert target (renameInfo rename c)
  IO.println s!"Rechecking {ns} ({renamed.size} declarations from {modules.size} modules)"
  let result ← Environment.replay renamed env
  for (n, _) in renamed do
    unless (result.checked.get.find? n).isSome do throwError "Missing linked declaration {n}"
  let (_, audit) := (((roots.map rename).forM CollectAxioms.collect).run result).run {}
  for ax in audit.axioms do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "Unexpected axiom {ax} in {ns}"
  setEnv result
  IO.println s!"Linked {ns} ({roots.size} roots) {audit.axioms}"

end StrongLink
