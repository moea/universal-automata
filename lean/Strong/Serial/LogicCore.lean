import LogicState

/-! Relate the one-hot data latches of the physical graph to the serial
    sweep. A projection fixes exactly the live registers, leaving unused
    latches at the bit values most recently clocked into them. -/
namespace CA.SerialLine.Logic
open Stream15.NoLast Stream15.Serial Rule54Lean Tag SourceMachine
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def rest (a : Data) : Data :=
  {a with seek:=false,run:=false,tail:=false,pad:=false,left:=false,right:=false}

def fields (w : Data) (p : Phase) : Data :=
  match p with
  | .valid => {w with left:=false,right:=false}
  | .left b => {w with left:=true,right:=false,valid:=b}
  | .right b x => {w with left:=false,right:=true,valid:=b,payload:=x}

def project (a : Data) : Circuit → Data
  | .stop => {rest a with stopped:=true}
  | .done q b => {rest a with stopped:=false,q:=q,scan:=b}
  | .seek q d w => {rest a with stopped:=false,q:=q,d:=d,seek:=true,carry:=w}
  | .busy q d b m p =>
    let x := {fields (rest a) p with stopped:=false,q:=q,d:=d}
    match m with
    | .wait w => {x with seek:=true,carry:=w}
    | .run w t => {x with scan:=b,run:=true,carry:=w,saved:=t}
    | .tail w => {x with scan:=b,tail:=true,carry:=w}
    | .pad => {x with scan:=b,pad:=true}
    | .done => {x with scan:=b}

def legal : Circuit → Prop
  | .busy _ _ _ (.wait _) p =>
    match p with | .valid => False | .left b | .right b _ => b=true
  | .busy _ _ _ .done _ => False
  | _ => True

def Rep (a : Data) (c : Circuit) := a = project a c ∧ legal c

theorem consume (t : Data) (c : Circuit) (b : Bool) (ok : Rep t c) :
    Rep (t.sample b) (Stream15.Serial.step c b).1 ∧ t.sent b = (Stream15.Serial.step c b).2 := by
  obtain ⟨h,valid⟩ := ok
  rw [h]
  cases c with
  | stop => simp [Rep,project,legal,rest,Data.sent,Data.sample,Stream15.Serial.step]
  | done q scan => simp [Rep,project,legal,rest,Data.sent,Data.sample,Stream15.Serial.step]
  | seek q d w => cases b <;> simp [Rep,project,legal,fields,rest,Data.sent,Data.sample,Stream15.Serial.step]
  | busy q d scan m p =>
    clear h
    cases p
    case' left h => cases h
    case' right h _ => cases h
    all_goals cases m <;> cases d
    all_goals simp [Rep,project,legal,fields,rest,Data.sent,Data.sample,Stream15.Serial.step,
      flag,payload,commit,Stream15.NoLast.tick,Stream15.take,Stream15.carry,Stream15.join,Stream15.zero] at valid ⊢

end CA.SerialLine.Logic
