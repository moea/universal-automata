import TuringLogspace

/-! Executable checks of the assembled tables on small programs. These
examples are independent of the proof and use arrays to materialize
the work tape after every step. -/
namespace Detector.TM.Tests
open Tracks Loader

private def run {n : Nat} (p : TM.Code n) (w : List Bool) (k : Nat) (q : p.Q)
    (tape : Array (Option (Array Bool))) (i j ticks : Nat) (out : List Bool) :
    Nat → Except String (List Bool × Nat)
  | 0 => .error s!"Test fuel exhausted at step {ticks}"
  | fuel+1 =>
    if j > k || i > w.length+1 then
      .error s!"Head outside bounds at step {ticks}, input {i}, work {j}, limit {k}"
    else
      let a : Data (Sym n) :=
        ⟨i,j,fun r => (tape[r]?.getD none).map (fun bits x => bits[x.val]?.getD false)⟩
      match step p.table w (q,a) with
      | none => .ok (out.reverse,ticks)
      | some ((q',b),e) =>
        let updated := tape.setIfInBounds j ((b.tape j).map Array.ofFn)
        run p w k q' updated b.input b.pos (ticks+1) (e.toList ++ out) fuel

private def check (writer : Writer) (c : Nat) (w : List Bool) : Except String Nat := do
  let p := machine writer c
  let k := columns c w.length
  let (out,ticks) ← run p w k p.start (Array.replicate (k+1) none) 0 0 0 [] 200000
  let expected := writer.output w ((c+1)*(w.length+1))
  if out == expected then return ticks
  else throw s!"Expected {expected}, observed {out}"

private def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).flatMap (fun u => [false::u,true::u])

private def writers : List (String × Writer) := [
  ("identity",⟨.size,.read .x⟩),
  ("prefix parity",⟨.size,.parity (.add .x (.lit 1)) (.read .x)⟩),
  ("Pascal transform",⟨.size,.parity (.add .x (.lit 1))
    (.ifLt (.band .x .y) .x (.lit 0) (.read .x))⟩),
  ("rounding and table bounds",⟨.round (.add .size (.lit 1)),
    .table [false,true,false,true,true,false] (.round .x)⟩),
  ("saturation and calls",⟨.add .size (.lit 40),.call (.sub (.lit 1) .x) (.add .x .y)⟩),
  ("sum and zero extension",⟨.add .size (.lit 1),.sum (.add .x (.lit 1)) (.read .x)⟩)]

#eval show IO Unit from do
  let mut cases := 0
  let mut steps := 0
  for (name,p) in writers do
    for c in [0,1,2] do
      for w in (List.range 4).flatMap words do
        match check p c w with
        | .error msg => throw (IO.userError s!"{name}, c={c}, w={w}. {msg}")
        | .ok ticks =>
          cases := cases+1
          steps := steps+ticks
  IO.println s!"Checked {cases} tape executions and {steps} transitions."

end Detector.TM.Tests
