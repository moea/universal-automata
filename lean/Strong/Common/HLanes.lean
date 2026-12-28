import HTrain

/-! Parallel input ports. A finite set of incoming streams supplies a circuit
whose isolated response to each arriving column is known. -/
namespace CA.Gate
set_option maxHeartbeats 1200000

/-- Doubled forward and transverse coordinates in the launch frame. -/
def forward (m : Frame) (p : Point) : Int :=
  (m.inv.act p.1 p.2).1 + (m.inv.act p.1 p.2).2

def lateral (m : Frame) (p : Point) : Int :=
  (m.inv.act p.1 p.2).1 - (m.inv.act p.1 p.2).2

theorem close_frame (m : Frame) (p q : Point) (h : Close 4 p q) :
    forward m p - 4 ≤ forward m q ∧ forward m q ≤ forward m p + 4 ∧
    lateral m p - 4 ≤ lateral m q ∧ lateral m q ≤ lateral m p + 4 := by
  unfold Close at h
  cases m <;> simp only [forward,lateral,Frame.inv,Frame.act] <;> omega

theorem train_bound (p : Point) (m : Frame) (g : Nat) (w : List Bool)
    (d : Int) (a : Point) (ha : a ∈ train (alongLine p m d) m g w) :
    forward m a ≤ forward m p + 2*d + 7 ∧
    lateral m p - 1 ≤ lateral m a ∧ lateral m a ≤ lateral m p + 1 := by
  obtain ⟨k,hk,b,hb⟩ := incoming_member _ _ _ _ ha
  cases b with
  | false => simp [packet,onBit] at hb
  | true =>
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
    have h : ∀ v ∈ H, v.1 + v.2 ≤ 7 ∧ -1 ≤ v.1 - v.2 ∧ v.1 - v.2 ≤ 1 := by decide
    have := h z hz
    cases m <;> simp only [forward,lateral,Frame.inv,Frame.act,alongLine] <;> omega

abbrev Streams := Point → List Bool

/-- Lanes at least 3.5 diagonal units apart. -/
def Parallel (m : Frame) (ps : Sites) : Prop :=
  ps.Pairwise fun p q => lateral m p + 7 ≤ lateral m q ∨ lateral m q + 7 ≤ lateral m p

/-- Bits still to arrive after n slots, advanced d steps relative to ports. -/
def lanes (m : Frame) (g : Nat) (data : Streams) (n : Nat) (d : Int) : Sites → Sites
  | [] => []
  | p::ps => train (alongLine p m d) m g ((data p).drop n) ++ lanes m g data n d ps

def heads (m : Frame) (data : Streams) (n : Nat) : Sites → Sites
  | [] => []
  | p::ps => packet p m (((data p).drop n).headD false) ++ heads m data n ps

theorem lanes_member (m : Frame) (g : Nat) (data : Streams) (n : Nat) (d : Int)
    (ps : Sites) (a : Point) (ha : a ∈ lanes m g data n d ps) :
    ∃ p ∈ ps, a ∈ train (alongLine p m d) m g ((data p).drop n) := by
  induction ps with
  | nil => simp [lanes] at ha
  | cons p ps ih =>
    rw [lanes,List.mem_append] at ha
    rcases ha with h|h
    · exact ⟨p,by simp,h⟩
    · obtain ⟨q,hq,h⟩ := ih h
      exact ⟨q,by simp [hq],h⟩

theorem lanes_step (r : Nat) (hr : r ∈ [453,461]) (m : Frame)
    (g : Nat) (hg : 20 ≤ g) (data : Streams) (n : Nat) (d : Int)
    (ps : Sites) (hp : Parallel m ps) :
    run r 2 (draw (lanes m g data n d ps)) = draw (lanes m g data n (d+1) ps) := by
  induction ps with
  | nil =>
    funext x y
    exact blank2 r hr x y
  | cons p ps ih =>
    obtain ⟨sep,par⟩ := List.pairwise_cons.mp hp
    have hs : Separate (train (alongLine p m d) m g ((data p).drop n))
        (lanes m g data n d ps) := by
      intro a ha b hb hc
      obtain ⟨q,hq,hb'⟩ := lanes_member _ _ _ _ _ _ _ hb
      have := sep q hq
      have one := train_bound _ _ _ _ _ _ ha
      have two := train_bound _ _ _ _ _ _ hb'
      have h := close_frame m _ _ hc
      omega
    funext x y
    rw [lanes,lanes,superpose2 r hr _ _ hs, ih par]
    unfold train
    rw [incoming_step _ hr _ _ _ (wide_tag hg _),along_add]
    simp [draw]

theorem lanes_flight (r : Nat) (hr : r ∈ [453,461]) (m : Frame)
    (g : Nat) (hg : 20 ≤ g) (data : Streams) (n : Nat) (d : Int)
    (ps : Sites) (hp : Parallel m ps) (T : Nat) :
    run r (2*T) (draw (lanes m g data n d ps)) = draw (lanes m g data n (d+T) ps) := by
  induction T with
  | zero => simp [run,iter]
  | succ T ih =>
    rw [Nat.mul_succ,show run r (2*T+2) (draw (lanes m g data n d ps)) =
        run r 2 (run r (2*T) (draw (lanes m g data n d ps))) from iter_add _ _ _ _,
        ih,lanes_step _ hr _ _ hg _ _ _ _ hp]
    simp [Int.add_assoc]

/-- The open entrance requirement mentions only sites of the circuit trace
with the current column already present. It does not depend on future bits. -/
def Mouth (m : Frame) (ps : Sites) (d : Int) (s : Sites) : Prop :=
  ∀ p ∈ ps, ∀ x ∈ s, forward m p + 2*d + 11 < forward m x ∨
    lateral m x + 5 < lateral m p ∨ lateral m p + 5 < lateral m x

theorem lanes_separate (m : Frame) (g : Nat) (data : Streams) (n : Nat) (d : Int)
    (ps s : Sites) (h : Mouth m ps d s) : Separate s (lanes m g data n d ps) := by
  intro a ha b hb hc
  obtain ⟨p,hp,hb'⟩ := lanes_member _ _ _ _ _ _ _ hb
  have := h _ hp _ ha
  have h1 := train_bound _ _ _ _ _ _ hb'
  have h2 := close_frame m _ _ hc
  omega

theorem train_drop (p : Point) (m : Frame) (g : Nat) (w : List Bool) (n : Nat) :
    train p m g (w.drop n) = packet p m ((w.drop n).headD false) ++
      train (alongLine p m (-(g:Int))) m g (w.drop (n+1)) := by
  rw [← List.drop_drop]
  cases w.drop n <;> rfl

theorem lanes_split (m : Frame) (g : Nat) (data : Streams) (n : Nat)
    (ps s : Sites) :
    draw (s ++ lanes m g data n 0 ps) =
      draw ((s ++ heads m data n ps) ++ lanes m g data (n+1) (-(g:Int)) ps) := by
  have eq (a : Point) : a ∈ lanes m g data n 0 ps ↔
      a ∈ heads m data n ps ∨ a ∈ lanes m g data (n+1) (-(g:Int)) ps := by
    induction ps with
    | nil => simp [lanes,heads]
    | cons p ps ih =>
      simp only [lanes,heads,along_zero,List.mem_append,ih]
      rw [train_drop p m g (data p) n,List.mem_append]
      grind
  funext x y
  simp [draw,eq]

/-- A circuit trace from one incoming column through the next slot boundary. -/
def Column (r : Nat) (m : Frame) (g : Nat) (ps : Sites)
    (s h t : Sites) : Prop :=
  ∃ f : Nat → Sites, draw (f 0) = draw (s ++ h) ∧ draw (f g) = draw t ∧
    (∀ i < g, run r 2 (draw (f i)) = draw (f (i+1))) ∧
    (∀ i < g, Mouth m ps ((i:Int)-g) (f i))

theorem draw_append_congr (s t v : Sites) (e : draw s = draw t) :
    draw (s ++ v) = draw (t ++ v) := by
  funext x y
  have h := congrFun (congrFun e x) y
  simp [draw] at h ⊢
  simp [h]

theorem lanes_accept (r : Nat) (hr : r ∈ [453,461]) (m : Frame)
    (g : Nat) (hg : 20 ≤ g) (data : Streams) (n : Nat)
    (ps : Sites) (hp : Parallel m ps) (s t : Sites)
    (hc : Column r m g ps s (heads m data n ps) t) :
    run r (2*g) (draw (s ++ lanes m g data n 0 ps)) =
      draw (t ++ lanes m g data (n+1) 0 ps) := by
  obtain ⟨f,h0,hg',step,mouth⟩ := hc
  have h := pair_film r hr f (fun i => lanes m g data (n+1) ((i:Int)-g) ps)
    g step (by
      intro i _
      rw [lanes_step _ hr _ _ hg _ _ _ _ hp,show (i:Int)-g+1=((i+1:Nat):Int)-g by omega])
      (fun i hi => lanes_separate _ _ _ _ _ _ _ (mouth _ hi))
  change run r (2*g) (draw (f 0 ++ lanes m g data (n+1) ((0:Nat)- (g:Int)) ps)) =
      draw (f g ++ lanes m g data (n+1) ((g:Int)-g) ps) at h
  rw [show ((0:Nat):Int)-g= -(g:Int) by omega,show (g:Int)-g=0 by omega,
    draw_append_congr _ _ _ h0,draw_append_congr _ _ _ hg'] at h
  rw [lanes_split]
  exact h

/-- A finite initial seed runs all the isolated slot traces. No new sites are
injected while the automaton evolves. -/
theorem lanes_drive (r : Nat) (hr : r ∈ [453,461]) (m : Frame)
    (g : Nat) (hg : 20 ≤ g) (data : Streams) (ps : Sites) (hp : Parallel m ps)
    (s : Nat → Sites) (N : Nat)
    (hc : ∀ n < N, Column r m g ps (s n) (heads m data n ps) (s (n+1))) :
    run r (2*g*N) (draw (s 0 ++ lanes m g data 0 0 ps)) =
      draw (s N ++ lanes m g data N 0 ps) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Nat.mul_succ,show run r (2*g*N+2*g) (draw (s 0 ++ lanes m g data 0 0 ps)) =
      run r (2*g) (run r (2*g*N) (draw (s 0 ++ lanes m g data 0 0 ps)))
      from iter_add _ _ _ _,ih (fun n h => hc n (by omega))]
    exact lanes_accept r hr m g hg data N ps hp _ _ (hc _ (by omega))

theorem lanes_empty (m : Frame) (g : Nat) (data : Streams) (N : Nat) (d : Int)
    (ps : Sites) (h : ∀ p ∈ ps, (data p).length ≤ N) :
    lanes m g data N d ps = [] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [lanes,List.drop_eq_nil_of_le (h p (by simp)),ih (fun q hq => h _ (by simp [hq]))]
    rfl

theorem lanes_finish (r : Nat) (hr : r ∈ [453,461]) (m : Frame)
    (g : Nat) (hg : 20 ≤ g) (data : Streams) (ps : Sites) (hp : Parallel m ps)
    (s : Nat → Sites) (N : Nat)
    (hc : ∀ n < N, Column r m g ps (s n) (heads m data n ps) (s (n+1)))
    (h : ∀ p ∈ ps, (data p).length ≤ N) :
    run r (2*g*N) (draw (s 0 ++ lanes m g data 0 0 ps)) = draw (s N) := by
  rw [lanes_drive _ hr _ _ hg _ _ hp _ _ hc,lanes_empty _ _ _ _ _ _ h,List.append_nil]

end CA.Gate
