import PortMovie

/-! A bank with any finite number of vertical through flights.
Times are diagonal steps after qQ, and columns are measured relative
to the bank origin. The H anchor at a crossing is half-integral in
both diagonal coordinates, as in the physical layout. -/
namespace CA.Echo.Port.Cross
open Gate.Assembly Lead Diagonal.Pair.Echo
set_option maxHeartbeats 2200000

structure Wire where
  t : Nat
  col : Int
  dir : Gate.Frame
  bus : Nat

abbrev Inputs := Nat → Bool

/-- A straight H segment crosses the line when the lower integer part
of its transverse anchor passes through zero. -/
def Wire.anchor (w : Wire) : Gate.Point := (21+w.col,20+w.col)

def Wire.pos (w : Wire) (a : Nat) := Gate.alongLine w.anchor w.dir ((a:Int)-w.t)

def Wire.atTime (w : Wire) (b : Inputs) (a : Nat) :=
  Gate.draw (Gate.packet (w.pos a) w.dir (b w.bus))

def valid (Q : Nat) (w : Wire) : Bool :=
  !w.dir.horizontal &&
  decide (-(Q:Int) ≤ 32*w.col ∧ 32*w.col ≤ Q) &&
  decide ((5*Q + 16*128 ≤ 16*w.t ∧ 16*(w.t+128) ≤ 7*Q) ∨
          (11*Q + 16*128 ≤ 16*w.t ∧ 16*(w.t+128) ≤ 13*Q))

def apart (w v : Wire) : Bool := decide (w.col+4 ≤ v.col ∨ v.col+4 ≤ w.col)

def check (Q : Nat) : List Wire → Bool
  | [] => true
  | w::ws => valid Q w && ws.all (apart w) && check Q ws

theorem checks (Q : Nat) (ws : List Wire) (ok : check Q ws = true) :
    (∀ w ∈ ws, valid Q w = true) ∧ ws.Pairwise (fun w v => apart w v = true) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨good,sep⟩ := ih ok.2
    exact ⟨fun v hv => (List.mem_cons.mp hv).elim
        (fun e => e.symm ▸ ok.1.1) (good v),
      List.pairwise_cons.mpr ⟨ok.1.2,sep⟩⟩

theorem step (r : Nat) (hr : r ∈ [453,461]) (w : Wire) (b : Inputs) (a : Nat) :
    Gate.run r 2 (w.atTime b a) = w.atTime b (a+1) := by
  unfold Wire.atTime Wire.pos
  rw [Gate.packet_step r hr,Gate.along_add,
    show (a:Int)-w.t+1=(↑(a+1 : Nat):Int)-w.t by omega]

theorem travel (r : Nat) (hr : r ∈ [453,461]) (w : Wire) (b : Inputs) (a n : Nat) :
    Gate.run r (2*n) (w.atTime b a) = w.atTime b (a+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,show Gate.run r (2*n+2) (w.atTime b a) =
      Gate.run r 2 (Gate.run r (2*n) (w.atTime b a)) from iter_add _ _ _ _,
      ih,step _ hr,Nat.add_assoc]

theorem support (w : Wire) (b : Inputs) (a : Nat) (vert : w.dir.horizontal=false)
    (x y : Int) (h : w.atTime b a x y = true) :
    40+2*w.col ≤ x+y ∧ x+y ≤ 42+2*w.col ∧
      ((-10+2*((a:Int)-w.t) ≤ x-y ∧ x-y ≤ 12+2*((a:Int)-w.t)) ∨
       (-10-2*((a:Int)-w.t) ≤ x-y ∧ x-y ≤ 12-2*((a:Int)-w.t))) := by
  have mem : (x,y) ∈ Gate.packet (w.pos a) w.dir (b w.bus) := of_decide_eq_true h
  cases bit : b w.bus with
  | false => simp [bit,Gate.packet,Gate.onBit] at mem
  | true =>
    simp only [bit,Gate.packet,Gate.onBit,ite_true,Gate.pose,List.mem_map] at mem
    obtain ⟨p,hp,eq⟩ := mem
    have g := Gate.support Gate.H (.inl rfl) w.dir p hp
    cases dir : w.dir <;>
      simp [Wire.pos,Wire.anchor,Gate.alongLine,Gate.bound,dir,Gate.Frame.horizontal,
        Gate.Frame.act] at vert eq g <;> omega

theorem distinct (Q : Nat) (w v : Wire) (b : Inputs) (a : Nat)
    (hw : valid Q w = true) (hv : valid Q v = true) (sep : apart w v = true) :
    SeparateAt 4 (w.atTime b a) (v.atTime b a) := by
  intro x y rx i j ri close
  simp only [valid,Bool.and_eq_true,Bool.not_eq_true'] at hw hv
  simp only [apart,decide_eq_true_eq] at sep
  have g := support _ _ _ hw.1.1 _ _ rx
  have f := support _ _ _ hv.1.1 _ _ ri
  simp only [Gate.Close] at close
  omega

/-- Uniform quantitative clearance at every instant when a through
packet could be within four physical cells of a live memory cell. -/
theorem separate (k : Nat) (hk : 2 ≤ k)
    (W : Stream) (q a : Nat) (w : Wire) (b : Inputs) (ok : valid (2^k) w = true) :
    SeparateAt 4 (spent k W q a) (w.atTime b a) := by
  intro x y live i j on close
  have eq := line k _ _ x y live
  subst y
  simp only [valid,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  have g := support _ _ _ ok.1.1 _ _ on
  simp only [Gate.Close] at close
  have arrival : a ≤ w.t+8 ∧ w.t ≤ a+8 := by omega
  have col : 2*w.col-4 ≤ 2*(x-20+0) ∧ 2*(x-20+0) ≤ 2*w.col+6 := by omega
  have gap : field k (history W (q+1)) (q*2^k+a) (x-20+0) (x-20+0) = false := by
    rcases ok with ⟨⟨_,hw⟩,u|v⟩
    · exact first_corridor k hk _ q a (by omega) (by omega) _ (by omega) (by omega)
    · exact second_corridor k (by omega) _ q a (by omega) (by omega) _ (by omega) (by omega)
  exact Bool.false_ne_true (gap.symm.trans live)

#print axioms separate

def beams (ws : List Wire) (b : Inputs) (a : Nat) :=
  ws.map fun w => w.atTime b a

def plane (k : Nat) (W : Stream) (q : Nat) (ws : List Wire) (b : Inputs) (a : Nat) :=
  cover (spent k W q a :: beams ws b a)

theorem wires_clear (Q : Nat) (a : Nat) (ws : List Wire) (b : Inputs)
    (ok : check Q ws = true) :
    (beams ws b a).Pairwise (SeparateAt 4) := by
  obtain ⟨good,sep⟩ := checks Q ws ok
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    have rest : check Q ws = true := by
      simp only [check,Bool.and_eq_true] at ok
      exact ok.2
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun v hv => good v (by simp [hv])) tail⟩
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact distinct Q _ _ _ _ (good w (by simp)) (good v (by simp [hv])) (head v hv)

theorem clear (z : Setup) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) (a : Nat) :
    (spent z.k W q a :: beams ws b a).Pairwise (SeparateAt 4) := by
  refine List.pairwise_cons.mpr ⟨?_,wires_clear _ _ _ _ ok⟩
  intro p hp
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
  exact separate z.k z.exp _ _ _ _ _ ((checks _ _ ok).1 _ hw)

theorem plane_step (z : Setup) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) (a : Nat) :
    Gate.run z.r 2 (plane z.k W q ws b a) = plane z.k W q ws b (a+1) := by
  have l : Gate.run z.r 2 (spent z.k W q a) = spent z.k W q (a+1) :=
    spent_free z.r z.host z.k z.exp W q a 1
  unfold plane
  rw [many 2 _ (Gate.light2 z.r) (diagonal_blank _ z.host) _ (clear z W q ws ok b a)]
  simp only [List.map_cons,l,beams,List.map_map,Function.comp_def,step _ z.host]

theorem traversal (z : Setup) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) (a n : Nat) :
    Gate.run z.r (2*n) (plane z.k W q ws b a) = plane z.k W q ws b (a+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,show Gate.run z.r (2*n+2) (plane z.k W q ws b a) =
        Gate.run z.r 2 (Gate.run z.r (2*n) (plane z.k W q ws b a)) from iter_add _ _ _ _,
        ih,plane_step z W q ws ok b,Nat.add_assoc]

theorem bounded (k : Nat) (W : Stream) (q : Nat) (ws : List Wire)
    (b : Inputs) (a : Nat) : Bounded (plane k W q ws b a) := by
  apply bounded_cover
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hs
  · exact slice_finite _ _ _
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
  exact drawn _

/-- Arbitrarily many straight H trajectories on the same plane as the
memory, on any common interval. Outside that interval the caller can
hand each H to a turn or any other proved physical movie. -/
def movie (z : Setup) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) (a n : Nat) : Gate.Movie z.r n where
  first := plane z.k W q ws b a
  last := plane z.k W q ws b (a+n)
  finite := bounded _ _ _ _ _ _
  transition := traversal z W q ws ok b a n

theorem frame (z : Setup) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) (a n t : Nat) :
    (movie z W q ws ok b a n).frame t = plane z.k W q ws b (a+t) :=
  traversal z W q ws ok b a t

theorem last_idle (z : Setup) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) (a f : Nat) (h : a+f ≤ 2^z.k) :
    (movie z W q ws ok b a (2^z.k-(a+f))).last =
      join (Lead.waiting z.k W (q+1) f) (cover (beams ws b (2^z.k-f))) := by
  have endline := gap z.r z.host z.k z.exp W q a f h
  rw [spent_free z.r z.host z.k z.exp] at endline
  change join (spent z.k W q (a+(2^z.k-(a+f)))) (cover (beams ws b (a+(2^z.k-(a+f))))) = _
  rw [endline,show a+(2^z.k-(a+f))=2^z.k-f by omega]

#print axioms movie
#print axioms frame
#print axioms last_idle
end CA.Echo.Port.Cross
