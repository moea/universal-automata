import FreeProgram

/-! A sparse word in elementary Rule 54. We use one quiet sample, six
front bits, a single program bit, and five and four bits at the train ends.
Positions are relative to an arbitrary elementary origin, with no clock. -/
namespace Detector.Unrestricted
open Rule54 Rule54Lean Manifest Program

abbrev gap : Int := 8388608
abbrev reach : Int := 106009 * Layout.P
abbrev last : Int := gap + 9996

def window (r : Row) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => r i :: window r (i+1) n

structure Match (r : Row) (X : Int) : Prop where
  front : window r (X+3) 6 = [false,false,true,true,true,true]
  lead : window r (X+4*gap-3) 5 = [true,false,true,false,false]
  tail : window r (X+4*last-2) 4 = [false,true,false,false]
  clock : window r (X+Layout.P) 3 = [true,true,false]
  phase : r (X-4*reach+9) = false

/-- The observed elementary time is either a grouped instant or two
steps before one. In the latter case only the forced interiors survive. -/
def frontTest (late : Bool) (u v w : Nibble) : Bool :=
  if late then u.getLsbD 0 && !(v.getLsbD 3) && !(v.getLsbD 2)
  else !(u.getLsbD 0) && (v == 7) && w.getLsbD 3

structure GroupHit (x : BRow) (q i : Int) (late : Bool) : Prop where
  whereLeft : q + gap - 1 ≤ i
  whereRight : i ≤ q + gap
  front : frontTest late (x q) (x (q+1)) (x (q+2)) = true
  lead : (x i).getLsbD 2 = false
  tail : (x (i+9996)).getLsbD 2 = false
  phase : late = false → (x (q-reach+2)).getLsbD 2 = false

private theorem pos (r : Row) (i : Int) :
    (group r i).getLsbD 2 = r (4*i+1) ∧ (group r i).getLsbD 0 = r (4*i+3) ∧
    (group r i).getLsbD 3 = r (4*i) := by
  unfold group
  generalize r (4*i) = a; generalize r (4*i+1) = b
  generalize r (4*i+2) = c; generalize r (4*i+3) = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem onTime {r : Row} {X q : Int} (m : Match r X) (e : X=4*q) :
    GroupHit (group r) q (q+gap) false := by
  subst X
  obtain ⟨f,a,b,_,p⟩ := m
  simp +arith [window] at f a b
  refine ⟨by omega,by omega,?_,?_,?_,fun _ => ?_⟩
  · rw [frontTest, if_neg (by decide), (pos _ _).2.1, (pos _ _).2.2]
    simp +arith [group, f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1,f.2.2.2.2.2]
    try rfl
  · rw [(pos _ _).1, show 4*(q+gap)+1 = 4*q+4*gap+1 by omega, a.2.2.2.2]
  · rw [(pos _ _).1, show 4*(q+gap+9996)+1 = 4*q+4*last+1 by unfold last; omega,b.2.2.2]
  · rw [(pos _ _).1,show 4*(q-reach+2)+1 = 4*q-4*reach+9 by omega,p]

private theorem afterTwo (r : Row) (i : Int) :
    steps 2 r i = two (r (i-2)) (r (i-1)) (r i) (r (i+1)) (r (i+2)) := by
  simp +arith [steps, step, two]

private theorem frontAfter {r : Row} {i : Int}
    (h : window r i 6 = [false,false,true,true,true,true]) :
    steps 2 r (i+2) = true ∧ steps 2 r (i+3) = false ∧ steps 2 r (i+4) = false := by
  simp +arith [window] at h
  simp +arith [afterTwo,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,two,cell]

private theorem leadAfter {r : Row} {i : Int}
    (h : window r i 5 = [true,false,true,false,false]) :
    steps 2 r (i+2) = false := by
  simp +arith [window] at h
  simp +arith [afterTwo,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,two,cell]

private theorem tailAfter {r : Row} {i : Int}
    (h : window r i 4 = [false,true,false,false]) :
    steps 2 r (i+1) = false := by
  simp +arith [window] at h
  simp +arith [afterTwo,h.1,h.2.1,h.2.2.1,h.2.2.2,two,cell]

theorem twoLater {r : Row} {X q : Int} (m : Match r X) (e : X+2=4*q) :
    GroupHit (group (steps 2 r)) q (q+gap-1) true := by
  obtain ⟨u,v,w⟩ := frontAfter m.front
  refine ⟨by omega,by omega,?_,?_,?_,by simp⟩
  · rw [frontTest,if_pos rfl,(pos _ _).2.1,(pos _ _).2.2,(pos _ _).1,
      show 4*q+3=X+3+2 by omega,show 4*(q+1)+1=X+3+4 by omega,
      show 4*(q+1)=X+3+3 by omega,u,v,w]; rfl
  · rw [(pos _ _).1,show 4*(q+gap-1)+1=X+4*gap-3+2 by omega,leadAfter m.lead]
  · rw [(pos _ _).1,show 4*(q+gap-1+9996)+1=X+4*last-2+1 by unfold last; omega,tailAfter m.tail]

end Detector.Unrestricted
