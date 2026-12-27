import Boundary

/-! The executable short descriptions are proved equal to the original specifications. The proposed exponent must also agree with the upstream rounding rule. -/
namespace Replay
open Rule54 Rule54Lean Rule54Lean.Manifest Rule54Lean.BulkCases

def litWord (s : String) := short (hex s)
def trainE (n : Nat) := face (train n)
def record (k : Nat) := cat (cat (litWord "f8") (rep 7 k)) (litWord "e1")
def recv := cat (litWord "c38771df") (rep 7 (2*q-9))
def send := cat (litWord "11ddd11d") (rep 1 (4*q-6))

def writeCases (d h : Nat) (b : Bool) (t : Nat) : List Small :=
  let s := h+d
  let A : Int := 16*(s:Int)+64
  let tick : Int := t
  let own := record (if b then 18 else 2)
  let low := if b then train 4 else litWord "1"
  let high := if b then train (4+d) else cat (litWord "1dddddd") (train d)
  let highReply := face (rep 1 (4*h))
  let tm := if b then cat (cat (litWord "c") (rep 7 (2*s-9))) (litWord "c7e1f70e1")
    else cat (cat (litWord "f") (rep 7 (2*s-2))) (litWord "e1c7ef")
  let turn := face (cat (rep 1 (4*s-2)) (if b then litWord "ddd11" else cat (rep 13 8) (litWord "1d1")))
  let erase := face (if b then cat (rep 1 (4*s+38)) (litWord "d11") else
    cat (cat (cat (rep 1 (4*s-10)) (litWord "ddd")) (rep 1 12)) (litWord "d11"))
  let fixture := Small.mk t
  let creates := if b then [] else
    [fixture [(0,cat (litWord "c7ee1") own),(A,train 1)] [(5,own),(A-tick+3,low)],
     fixture [(0,cat (litWord "c7ee1") own),(A,train (1+d))] [(5,own),(A-tick+3,high)]]
  let main := [
    fixture [(0,tm),(A,low)] [(tick-A+(if b then -34 else -2),turn)],
    fixture [(0,tm),(A,high)] [(tick-A+(if b then -37 else -2),highReply)],
    fixture [(0,own),(-A,turn)] [(tick-A+(if b then -39 else 0),erase)],
    fixture [(0,own),(-A,highReply)] [(0,own),(tick-A-4*(h:Int)+2,trainE h)]]
  let normal := [2,18].map fun k =>
    fixture [(0,record k),(-A,erase)]
      [(0,record k),(tick-A-4*(s:Int)+(if b then -37 else 2),trainE (s+(if b then 10 else 1)))]
  creates ++ main ++ normal

set_option maxHeartbeats 3000000
theorem writer_eq (d h : Nat) (b : Bool) :
    (Manifest.writer d h b).map reduce = writeCases d h b (ceilPow (4*(16*(h+d)+64))) := by
  cases b <;> simp only [Manifest.writer, Id.run, pure, List.cons_append,List.nil_append,
    List.map_cons,List.map_nil,Bool.false_eq_true,if_false,if_true,reduce,shrink,
    term,turned,erased,E,T,short_east,short_append,short_B,short_run] <;> rfl

def prepare (k : Nat) : Key → Small
  | .west r n j =>
    let a : Int := (record r).len+2
    let w := if j=0 then train n else if j=1 then rep 1 (4*n) else cat (litWord "11d") (rep 1 (4*n-2))
    ⟨time,[(0,record r),(a,w)],[(0,record r),(a+1-(time:Int),train n)]⟩
  | .eastward r n =>
    let a : Int := -8*(n:Int)-12
    ⟨time,[(0,record r),(a,trainE n)],[(0,record r),(a+(time:Int)-1,trainE n)]⟩
  | .passive n =>
    ⟨time,[(0,recv),(1-8*(n:Int),trainE n)],[(23+4*(n:Int)-(time:Int),rep 1 (4*(q-n)))]⟩
  | .active => ⟨time,[(0,recv),(-15,trainE 2)],[(19-(time:Int),send)]⟩
  | .overflow =>
    let m := q+2
    ⟨time,[(0,recv),(1-8*(m:Int),trainE m)],[(1-8*(m:Int)+(time:Int),trainE 2)]⟩
  | .head r =>
    let a : Int := (record r).len+2
    ⟨time,[(0,record r),(a,send)],[(a+1-(time:Int),cat (litWord "11d") (rep 1 (4*q+2*r-2)))]⟩
  | .writer d h b i => (writeCases d h b (2^k))[i]?.getD (reduce (fixed []))

def delay (k : Nat) : Key → Bool
  | .writer d h _ _ =>
    let n := 4*(16*(h+d)+64)
    decide (0 < k ∧ 2^(k-1) < n ∧ n ≤ 2^k)
  | _ => true

theorem correct (k : Nat) (key : Key) (ok : delay k key = true) :
    reduce (spec key) = prepare k key := by
  have recLen (r : Nat) : (T r).length = (record r).len := by
    change (short (T r)).len = _
    rw [T,short_append,short_append,short_run]; rfl
  cases key with
  | writer d h b i =>
    let n := 4*(16*(h+d)+64)
    have z : 0 < k ∧ 2^(k-1) < n ∧ n ≤ 2^k := of_decide_eq_true ok
    have hn : n-1 ≠ 0 := by have := Nat.pow_pos (n:=k-1) (show 0 < 2 by decide); omega
    have a := (Nat.log2_lt hn (k:=k)).mpr (by omega)
    have b' := (Nat.le_log2 hn (k:=k-1)).mpr (by omega)
    have ce : ceilPow n = 2^k := by unfold ceilPow; rw [show (n-1).log2+1=k by omega]
    have w := writer_eq d h b
    rw [show ceilPow (4*(16*(h+d)+64)) = _ from ce] at w
    rw [spec,prepare,←w,List.getElem?_map]
    cases (Manifest.writer d h b)[i]? <;> rfl
  | west r n j =>
    simp only [spec,passWest,form,reduce,shrink,List.map_cons,List.map_nil,recLen,prepare]
    split <;> (try split) <;> simp only [T,R,short_append,short_run,short_B] <;> rfl
  | _ =>
    all_goals simp only [spec,passEast,Manifest.passive,Manifest.active,Manifest.overflow,readHead,
      reduce,shrink,List.map_cons,List.map_nil,recLen,prepare] <;> simp only [E,T,V,Y,short_east,short_append,
      short_run,short_B] <;> rfl

theorem finish (key : Key) (k : Nat) (a b c d x y : Tree)
    (j : J k a b x ∧ J k c d y)
    (ok : (delay k key && check k a b c d x y (prepare k key)) = true) :
    (spec key).Valid := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
  apply sound k a b c d x y _ j.1 j.2
  rwa [correct k key h₁]
end Replay
