import PortCross

/-! Truncating the through paths at their actual handoff points.
The interval for a crossing is [τ−128,τ+128]. No claim is needed
about the path beyond this interval. The payload on either side
of every cut splits exactly into continuing traffic and boundary Hs. -/
namespace CA.Echo.Port.Cross
open Gate.Assembly Lead
set_option maxHeartbeats 1800000

def liveAt (t : Nat) (w : Wire) := decide (w.t ≤ t+128 ∧ t < w.t+128)
def middle (t : Nat) (w : Wire) := decide (w.t < t+128 ∧ t < w.t+128)
def arriving (t : Nat) (w : Wire) := decide (w.t = t+128)
def leaving (t : Nat) (w : Wire) := decide (t = w.t+128)

def carry (k : Nat) (W : Stream) (q : Nat) (ws : List Wire) (b : Inputs) (t : Nat) :=
  plane k W q (ws.filter (middle t)) b t

def enter (ws : List Wire) (b : Inputs) (t : Nat) :=
  cover (beams (ws.filter (arriving t)) b t)

def exit (ws : List Wire) (b : Inputs) (t : Nat) :=
  cover (beams (ws.filter (leaving t)) b t)

theorem subset (Q : Nat) (ws : List Wire) (ok : check Q ws = true) (p : Wire → Bool) :
    check Q (ws.filter p) = true := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
    rw [List.filter_cons]
    split
    · rw [check,Bool.and_eq_true,Bool.and_eq_true]
      refine ⟨⟨ok.1.1,List.all_eq_true.mpr ?_⟩,ih ok.2⟩
      exact fun v hv => ok.1.2 _ (List.mem_filter.mp hv).1
    · exact ih ok.2

private theorem combine (ws : List Wire) (b : Inputs) (t : Nat) (s : C)
    (p f g : Wire → Bool) (h : ∀ w, p w = (f w || g w)) :
    cover (s :: beams (ws.filter p) b t) =
      join (cover (s :: beams (ws.filter f) b t)) (cover (beams (ws.filter g) b t)) := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [cover,join,Bool.or_eq_true,member_cover,beams,List.mem_map,List.mem_filter,h]
  simp only [and_or_left,or_and_right,exists_or,or_assoc]

theorem incoming (k : Nat) (W : Stream) (q : Nat) (ws : List Wire) (b : Inputs) (t : Nat) :
    plane k W q (ws.filter (liveAt t)) b t =
      join (carry k W q ws b t) (enter ws b t) := by
  unfold plane carry enter
  apply combine
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [liveAt,middle,arriving,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem outgoing (k : Nat) (W : Stream) (q : Nat) (ws : List Wire) (b : Inputs) (t : Nat) :
    plane k W q (ws.filter (liveAt t)) b (t+1) =
      join (carry k W q ws b (t+1)) (exit ws b (t+1)) := by
  unfold plane carry exit
  apply combine
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [liveAt,middle,leaving,Bool.or_eq_true,decide_eq_true_eq]
  omega

/-- One physical interval of the open strip, without any changes to
the memory at the two boundaries. All entries and exits are H packets. -/
def strip (z : Setup) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) (t : Nat) : Gate.Movie z.r 1 :=
  movie z W q _ (subset _ ws ok (liveAt t)) b t 1

theorem strip_first (z : Setup) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) (t : Nat) :
    (strip z W q ws ok b t).first = join (carry z.k W q ws b t) (enter ws b t) :=
  incoming _ _ _ _ _ _

theorem strip_last (z : Setup) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) (t : Nat) :
    (strip z W q ws ok b t).last = join (carry z.k W q ws b (t+1)) (exit ws b (t+1)) :=
  outgoing _ _ _ _ _ _

theorem transport (z : Setup) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) (t : Nat) :
    Gate.run z.r 2 (join (carry z.k W q ws b t) (enter ws b t)) =
      join (carry z.k W q ws b (t+1)) (exit ws b (t+1)) := by
  rw [←strip_first z W q ws ok,←strip_last z W q ws ok]
  exact (strip z W q ws ok b t).transition

def cut (z : Setup) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) (t : Nat) :
    Cut 2 (Gate.run z.r 2) (join (carry z.k W q ws b t) (enter ws b t))
      (join (carry z.k W q ws b (t+1)) (exit ws b (t+1))) :=
  Gate.Assembly.singleton (transport z W q ws ok b t)

theorem boundary (Q : Nat) (ws : List Wire) (ok : check Q ws = true) (t : Nat)
    (edge : t ≤ 128 ∨ Q ≤ t+128) :
    ws.filter (middle t) = [] ∧ ws.filter (arriving t) = [] ∧ ws.filter (leaving t) = [] := by
  have good := (checks Q ws ok).1
  refine ⟨?_,?_,?_⟩ <;>
    apply List.filter_eq_nil_iff.mpr <;>
    intro w hw <;>
    have test := good w hw <;>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at test <;>
    simp only [middle,arriving,leaving,decide_eq_true_eq] <;> omega

theorem empty_edge (k : Nat) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^k) ws = true) (b : Inputs) (t : Nat) (edge : t ≤ 128 ∨ 2^k ≤ t+128) :
    carry k W q ws b t = spent k W q t ∧ enter ws b t = dark ∧ exit ws b t = dark := by
  obtain ⟨u,v,w⟩ := boundary _ _ ok t edge
  unfold carry plane enter exit
  rw [u,v,w]
  exact ⟨cover_one _,rfl,rfl⟩

theorem initial (z : Setup) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) :
    (strip z W q ws ok b 128).first = spent z.k W q 128 := by
  obtain ⟨u,v,_⟩ := empty_edge z.k W q ws ok b 128 (by omega)
  rw [strip_first,u,v,join_blank]

theorem final (z : Setup) (big : 256 ≤ 2^z.k) (W : Stream) (q : Nat) (ws : List Wire)
    (ok : check (2^z.k) ws = true) (b : Inputs) :
    (strip z W q ws ok b (2^z.k-129)).last = Lead.waiting z.k W (q+1) 128 := by
  obtain ⟨u,_,v⟩ := empty_edge z.k W q ws ok b (2^z.k-129+1) (by omega)
  rw [strip_last,u,v,join_blank]
  unfold spent Lead.waiting
  rw [Nat.succ_mul,show q*2^z.k+(2^z.k-129+1)=q*2^z.k+2^z.k-128 by omega]

#print axioms strip
#print axioms transport
#print axioms initial
#print axioms final
end CA.Echo.Port.Cross
