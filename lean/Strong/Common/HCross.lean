import GateTransport
/-! Physical separation of successively timed free flights. -/
namespace CA.Gate

def Close (r : Int) (p q : Point) : Prop :=
  p.1+p.2-r ≤ q.1+q.2 ∧ q.1+q.2 ≤ p.1+p.2+r ∧
  p.1-p.2-r ≤ q.1-q.2 ∧ q.1-q.2 ≤ p.1-p.2+r

def Separate (v w : Sites) : Prop := ∀ a ∈ v, ∀ b ∈ w, ¬ Close 4 a b

theorem light1 (r : Nat) (a b : Scene) (x y : Int)
    (h : ∀ i j, Close 1 (x,y) (i,j) → a i j = b i j) :
    (Rule.ofNat r).ca.step a x y = (Rule.ofNat r).ca.step b x y := by
  rw [Rule.step_eq,Rule.step_eq]
  congr 1 <;> apply h <;> simp only [Close] <;> omega

theorem light2 (r : Nat) (a b : Scene) (x y : Int)
    (h : ∀ i j, Close 2 (x,y) (i,j) → a i j = b i j) :
    run r 2 a x y = run r 2 b x y := by
  apply light1 r ((Rule.ofNat r).ca.step a) ((Rule.ofNat r).ca.step b)
  intro i j hij
  apply light1
  intro u v huv
  apply h
  simp only [Close] at *
  omega

theorem blank2 (r : Nat) (hr : r ∈ [453,461]) (x y : Int) :
    run r 2 (draw []) x y = false := by
  rw [show draw [] = fun _ _ => false by funext x y; simp [draw]]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl <;> simp only [run,iter,Rule.step_eq] <;> rfl

theorem superpose2 (r : Nat) (hr : r ∈ [453,461]) (s t : Sites)
    (sep : Separate s t) (x y : Int) :
    run r 2 (draw (s++t)) x y = (run r 2 (draw s) x y || run r 2 (draw t) x y) := by
  by_cases h : ∃ a ∈ s, Close 2 (x,y) a
  · obtain ⟨a,ha,hc⟩ := h
    have e : ∀ i j, Close 2 (x,y) (i,j) → (i,j) ∉ t := by
      intro i j ij hit
      apply sep _ ha _ hit
      simp only [Close] at *
      omega
    rw [light2 r (draw (s++t)) (draw s) x y (by
      intro i j ij; simp [draw,e _ _ ij]),
      light2 r (draw t) (draw []) x y (by
      intro i j ij; simp [draw,e _ _ ij]),blank2 r hr,Bool.or_false]
  · have e : ∀ i j, Close 2 (x,y) (i,j) → (i,j) ∉ s := by
      exact fun i j hc hit => h ⟨(i,j),hit,hc⟩
    rw [light2 r (draw (s++t)) (draw t) x y (by
      intro i j ij; simp [draw,e _ _ ij]),
      light2 r (draw s) (draw []) x y (by
      intro i j ij; simp [draw,e _ _ ij]),blank2 r hr,Bool.false_or]

theorem pair_film (r : Nat) (hr : r ∈ [453,461]) (a b : Nat → Sites) (T : Nat)
    (left : ∀ k < T, run r 2 (draw (a k)) = draw (a (k+1)))
    (right : ∀ k < T, run r 2 (draw (b k)) = draw (b (k+1)))
    (sep : ∀ k < T, Separate (a k) (b k)) :
    run r (2*T) (draw (a 0 ++ b 0)) = draw (a T ++ b T) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [Nat.mul_succ,show run r (2*T+2) (draw (a 0 ++ b 0)) =
      run r 2 (run r (2*T) (draw (a 0 ++ b 0))) from iter_add _ _ _ _,
      ih (fun k h => left k (by omega)) (fun k h => right k (by omega))
        (fun k h => sep k (by omega))]
    funext x y
    rw [superpose2 r hr _ _ (sep T (by omega)),left T (by omega),right T (by omega)]
    simp [draw]

def along (p : Point) (m : Frame) (s : Sites) (i : Nat) :=
  pose (fly p m i) m s

theorem along_step (r : Nat) (hr : r ∈ [453,461]) (p : Point) (m : Frame)
    (s : Sites) (hs : s=H ∨ s=J) (i : Nat) :
    run r 2 (draw (along p m s i)) = draw (along p m s (i+1)) := by
  unfold along
  rw [←flight r hr p m s hs i, ←flight r hr p m s hs (i+1), Nat.mul_succ]
  exact (iter_add _ _ _ _).symm

def Frame.horizontal : Frame → Bool
  | .eye | .swap | .half | .anti => true
  | _ => false

def bound (m : Frame) (q : Point) : Prop :=
  let d := m.act q.1 q.2
  let s := if m.horizontal then (11:Int) else 1
  let t := if m.horizontal then (1:Int) else 11
  (-s) ≤ d.1+d.2 ∧ d.1+d.2 ≤ s ∧ -t ≤ d.1-d.2 ∧ d.1-d.2 ≤ t

instance (m : Frame) (q : Point) : Decidable (bound m q) := by
  unfold bound
  infer_instance

theorem support (s : Sites) (hs : s=H ∨ s=J) (m : Frame) :
    ∀ a ∈ s, bound m a := by
  rcases hs with rfl|rfl <;> cases m <;> decide +kernel

/-- All projections are doubled diagonal coordinates. -/
def crossingAt (p : Point) (m : Frame) (x y t : Int) : Prop :=
  p.1 + (m.act t t).1 = x ∧ p.2 + (m.act t t).2 = y

theorem horizontal_range (p : Point) (m : Frame) (s : Sites) (hs : s=H ∨ s=J)
    (x y t : Int) (hm : m.horizontal=true) (h : crossingAt p m x y t)
    (i : Nat) (a : Point) (ha : a ∈ along p m s i) :
    x-y-1 ≤ a.1-a.2 ∧ a.1-a.2 ≤ x-y+1 ∧
    ((x+y-11+2*(i-t) ≤ a.1+a.2 ∧ a.1+a.2 ≤ x+y+11+2*(i-t)) ∨
     (x+y-11-2*(i-t) ≤ a.1+a.2 ∧ a.1+a.2 ≤ x+y+11-2*(i-t))) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  have b := support s hs m z hz
  cases m <;> simp [bound,Frame.horizontal,Frame.act,crossingAt,fly] at hm h b ⊢ <;> omega

theorem vertical_range (p : Point) (m : Frame) (s : Sites) (hs : s=H ∨ s=J)
    (x y t : Int) (hm : m.horizontal=false) (h : crossingAt p m x y t)
    (i : Nat) (a : Point) (ha : a ∈ along p m s i) :
    x+y-1 ≤ a.1+a.2 ∧ a.1+a.2 ≤ x+y+1 ∧
    ((x-y-11+2*(i-t) ≤ a.1-a.2 ∧ a.1-a.2 ≤ x-y+11+2*(i-t)) ∨
     (x-y-11-2*(i-t) ≤ a.1-a.2 ∧ a.1-a.2 ≤ x-y+11-2*(i-t))) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  have b := support s hs m z hz
  cases m <;> simp [bound,Frame.horizontal,Frame.act,crossingAt,fly] at hm h b ⊢ <;> omega

/-- Exact simultaneous flight for any two orthogonal pulses with separated arrival times. -/
theorem timed_cross (r : Nat) (hr : r ∈ [453,461]) (p q : Point) (m n : Frame)
    (s w : Sites) (hs : s=H ∨ s=J) (hw : w=H ∨ w=J)
    (x y ta tb : Int) (hm : m.horizontal=true) (hn : n.horizontal=false)
    (hp : crossingAt p m x y ta) (hq : crossingAt q n x y tb)
    (gap : ta+20 ≤ tb ∨ tb+20 ≤ ta) (T : Nat) :
    run r (2*T) (draw (pose p m s ++ pose q n w)) =
      draw (along p m s T ++ along q n w T) := by
  have atzero (z : Point) (d : Frame) (k : Sites) : pose z d k = along z d k 0 := by
    cases d <;> simp [along,fly,Frame.act]
  rw [atzero p m,atzero q n]
  apply pair_film r hr _ _ T (fun i _ => along_step r hr p m s hs i)
    (fun i _ => along_step r hr q n w hw i)
  intro i _ a ha b hb hab
  have one := horizontal_range p m s hs x y ta hm hp i a ha
  have two := vertical_range q n w hw x y tb hn hq i b hb
  unfold Close at hab
  omega

end CA.Gate
