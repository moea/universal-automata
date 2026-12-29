import PortLeads

/-! Physical slot interval, including both free leads. No insertion or
removal occurs anywhere inside this interval. The initial slot starts
from an empty line before time zero, using the same input geometry. -/
namespace CA.Echo.Port.Lead
open Gate.Assembly Diagonal.Pair.Echo
set_option maxHeartbeats 1600000

def waiting (k : Nat) (W : Stream) (q d : Nat) :=
  slice k (history W q) (q*2^k-d) 0
def spent (k : Nat) (W : Stream) (q d : Nat) :=
  slice k (history W (q+1)) (q*2^k+d) 0

def start (k : Nat) (W A : Stream) (q : Nat) (s : Int) (d : Nat) :=
  join (waiting k W q d) (inbound s (-(d:Int)) (W q) (A q))

def finish (k : Nat) (W A : Stream) (q : Nat) (s : Int) (d : Nat) :=
  join (spent k W q d) (beam s d (reply W A q))

theorem join_blank (p : C) : join p dark = p := by
  funext x y; simp [join,dark]

theorem blank_join (p : C) : join dark p = p := by
  funext x y; simp [join,dark]

theorem beam_off (s u : Int) : beam s u false = dark := rfl
theorem pair_off (u : Int) : pair u false = dark := rfl

theorem waiting_zero (k : Nat) (W : Stream) (d : Nat) : waiting k W 0 d = dark := by
  funext x y
  simp [waiting,slice,history,field,state,Diagonal.Pair.paint,Diagonal.Pair.line,fold,dark]

theorem line (k : Nat) (ws : List Nat) (t : Nat) (x y : Int)
    (h : slice k ws t 0 x y = true) : x=y := by
  by_cases ne : x=y
  · exact ne
  rw [slice_off _ _ _ _ _ _ ne] at h
  contradiction

theorem wait_step (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (W : Stream) (q d : Nat) (hd : d+1 ≤ 2^k) :
    run r 2 (waiting k W q (d+1)) = waiting k W q d := by
  by_cases z : q=0
  · subst q
    rw [waiting_zero,waiting_zero]
    exact empty r hr 1
  have pos := Nat.mul_le_mul_right (2^k) (show 1 ≤ q by omega)
  rw [Nat.one_mul] at pos
  have old : ∀ w ∈ history W q, w*2^k ≤ q*2^k-(d+1) := by
    intro w h
    have p := Nat.mul_le_mul_right (2^k) (show w+1 ≤ q from ((in_history _ _ _).mp h).1)
    rw [Nat.succ_mul] at p
    omega
  have e := Bank.free r hr k (by omega) _ _ 1 old 0
  rw [show q*2^k-(d+1)+1=q*2^k-d by omega] at e
  exact e

theorem spent_free (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (W : Stream) (q d n : Nat) :
    run r (2*n) (spent k W q d) = spent k W q (d+n) := by
  have old : ∀ w ∈ history W (q+1), w*2^k ≤ q*2^k+d := by
    intro w h
    have p := Nat.mul_le_mul_right (2^k) (show w ≤ q by
      have := ((in_history _ _ _).mp h).1
      omega)
    omega
  unfold spent
  rw [Bank.free r hr k (by omega) _ _ n old 0,Nat.add_assoc]

theorem gap (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (W : Stream) (q d e : Nat) (hd : d+e ≤ 2^k) :
    run r (2*(2^k-(d+e))) (spent k W q d) = waiting k W (q+1) e := by
  rw [spent_free r hr k hk]
  unfold spent waiting
  rw [Nat.succ_mul,show q*2^k+(d+(2^k-(d+e)))=q*2^k+2^k-e by omega]

private theorem combined {r : Nat} (hr : r ∈ [453,461]) {p a q b : C}
    (hp : run r 2 p = q) (ha : Gate.run r 2 a = b) (sep : SeparateAt 4 p a) :
    run r 2 (join p a) = join q b :=
  (two 2 (Gate.run r 2) (Gate.light2 r) (diagonal_blank _ hr) p a sep).trans
    (by rw [←ha,←hp])

theorem read_step (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (W : Stream) (q : Nat) (s : Int) (b : Bool)
    (d : Nat) (hd : d+1 ≤ 2^k) (lo : 2 ≤ d) :
    run r 2 (join (waiting k W q (d+1)) (beam s (-(↑(d+1 : Nat) : Int)) b)) =
      join (waiting k W q d) (beam s (-(d:Int)) b) := by
  have step := beam_step r hr s (-(↑(d+1 : Nat) : Int)) b
  rw [show -(↑(d+1 : Nat) : Int)+1= -(d:Int) by omega] at step
  apply combined hr (wait_step r hr k hk W q d hd) step
  intro x y a i j h close
  have l := line k _ _ x y a
  have g := beam_support _ _ _ _ _ h
  simp only [Gate.Close] at close
  omega

theorem arrive (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A)
    (q : Nat) (s : Int) (d : Nat) (hd : d+1 ≤ 2^k) (lo : 4 ≤ d) :
    run r 2 (start k W A q s (d+1)) = start k W A q s d := by
  unfold start inbound
  cases w : W q with
  | false =>
    rw [pair_off,pair_off,blank_join,blank_join]
    exact read_step r hr k hk W q s (A q) d hd (by omega)
  | true =>
    obtain ⟨off,phase⟩ := ok.2 q w
    rw [off,beam_off,beam_off,join_blank,join_blank]
    have step := pair_step r hr (-(↑(d+1 : Nat) : Int)) (by omega) true
    rw [show -(↑(d+1 : Nat) : Int)+1= -(d:Int) by omega] at step
    apply combined hr (wait_step r hr k hk W q d hd) step
    intro x y a i j h close
    have l := line k _ _ x y a
    have g := pair_support _ _ _ _ h
    simp only [Gate.Close] at close
    by_cases z : q=0
    · subst q
      rw [waiting_zero] at a
      contradiction
    subst y
    have quiet := quiet_before k (by omega) (history W q) q (d+1) (by omega) (by omega) hd
      (fun m hm lt => phase m lt ((in_history _ _ _).mp hm).2)
      (x-20+0) (by omega) (by omega)
    exact Bool.false_ne_true (quiet.symm.trans a)

theorem depart (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A)
    (q : Nat) (s : Int)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int))
    (d : Nat) (_lo : 5 ≤ d) :
    run r 2 (finish k W A q s d) = finish k W A q s (d+1) := by
  unfold finish
  rw [Int.natCast_add,Int.natCast_one]
  apply combined hr (spent_free r hr k hk W q d 1) (beam_step r hr _ _ _)
  intro x y a i j h close
  have l := line k _ _ x y a
  have g := beam_support _ _ _ _ _ h
  simp only [Gate.Close] at close
  have on := g.1
  have no : q ∉ history W (q+1) := by
    intro yes
    have w := ((in_history _ _ _).mp yes).2
    simp [reply,(ok.2 q w).1] at on
  subst y
  have quiet := quiet_after k (by omega) (history W (q+1)) q d (by omega) no
    (x-20+0) (by omega) (by omega)
  exact Bool.false_ne_true (quiet.symm.trans a)

private theorem glue (r a b : Nat) (p : C) :
    run r (a+b) p = run r b (run r a p) := iter_add _ _ _ _

private theorem or_mix (k : Nat) (ws : List Nat) (t : Nat) (p : C)
    (off : ∀ x y, p x y = true → x≠y) :
    join (slice k ws t 0) p = mix (slice k ws t 0) p := by
  funext x y
  unfold join mix
  cases b : p x y
  · simp
  rw [slice_off _ _ _ _ _ _ (off _ _ b)]
  rfl

theorem center_in (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A)
    (q : Nat) (s : Int) :
    run r 18 (start k W A q s 4) =
      flight r s (W q) (A q) (before k W q) := by
  change run r (4+14) (join (waiting k W q 4)
    (join (pair (-4) (W q)) (beam s (-4) (A q)))) = _
  rw [glue]
  unfold flight
  rw [write_eq,read_eq]
  change _ = run r 14 (mix (run r 4 (mix (waiting k W q 4) (pair (-4) (W q))))
    (beam s (-2) (A q)))
  have wp : join (waiting k W q 4) (pair (-4) (W q)) =
      mix (waiting k W q 4) (pair (-4) (W q)) := by
    apply or_mix
    intro x y h
    have := pair_support _ _ _ _ h
    omega
  cases w : W q with
  | true =>
    rw [w] at wp
    rw [(ok.2 q w).1,beam_off,beam_off,join_blank,mix_zero,wp]
  | false =>
    rw [pair_off,blank_join,mix_zero]
    have st := read_step r hr k hk W q s (A q) 3 (by omega) (by omega)
    have st' := read_step r hr k hk W q s (A q) 2 (by omega) (by omega)
    change run r 2 (join (waiting k W q 4) (beam s (-4) (A q))) =
      join (waiting k W q 3) (beam s (-3) (A q)) at st
    change run r 2 (join (waiting k W q 3) (beam s (-3) (A q))) =
      join (waiting k W q 2) (beam s (-2) (A q)) at st'
    have go : run r 4 (waiting k W q 4) = waiting k W q 2 := by
      rw [show 4=2+2 from rfl,glue]
      exact (congrArg (run r 2) (wait_step r hr k hk W q 3 (by omega))).trans
        (wait_step r hr k hk W q 2 (by omega))
    rw [go,show 4=2+2 from rfl,glue,st,st']
    apply congrArg (run r 14)
    apply or_mix
    intro x y h
    have := beam_support _ _ _ _ _ h
    omega

theorem center_zero (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (W A : Stream) (ok : AllowedGap W A) (s : Int) :
    run r 18 (start k W A 0 s 4) = finish k W A 0 s 5 := by
  have blank : slice k [] 0 0 = dark := waiting_zero k W 4
  have seed : run r 8 (writeCut (W 0)) = spent k W 0 0 := by
    unfold spent
    rw [Nat.zero_mul,Nat.zero_add,show (1:Nat)=0+1 from rfl,history]
    cases W 0
    · change run r 8 dark = slice k [] 0 0
      rw [blank]
      exact empty r hr 4
    · change run r 8 (live (top ||| bottom)) = slice k [0] 0 0
      have put := Bank.append_mark k (by omega) [] 0
      rw [Nat.zero_mul,blank,zero_mix] at put
      exact (inject r hr).trans put
  unfold start inbound finish reply
  rw [ok.1,Bool.false_and,beam_off,beam_off,join_blank,join_blank,waiting_zero,blank_join]
  change run r (8+2*5) (pair (-4) (W 0)) = spent k W 0 5
  rw [←write_eq,glue,seed,spent_free r hr k hk]

theorem center (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A)
    (q : Nat) (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int)) :
    run r 18 (start k W A q s 4) = finish k W A q s 5 := by
  by_cases z : q=0
  · subst q
    exact center_zero r hr k hk W A ok s
  rw [center_in r hr k hk big W A ok,transactionGap r hr k hk big W A ok _ (by omega) s hs xl xr,
    send_eq]
  symm
  apply or_mix
  intro x y h
  have := beam_support _ _ _ _ _ h
  omega

#print axioms center

theorem approachGap (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A)
    (q : Nat) (s : Int) (d n : Nat) (lo : 4 ≤ d) (hi : d+n ≤ 2^k) :
    run r (2*n) (start k W A q s (d+n)) = start k W A q s d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show d+n.succ=d+n+1 by omega,show 2*n.succ=2+2*n by omega,glue,
      arrive r hr k hk big W A ok q s _ (by omega) (by omega)]
    exact ih (by omega)

theorem approach (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W A : Stream) (ok : Allowed W A)
    (q : Nat) (s : Int) (d n : Nat) (lo : 4 ≤ d) (hi : d+n ≤ 2^k) :
    run r (2*n) (start k W A q s (d+n)) = start k W A q s d :=
  approachGap r hr k hk big W A ok.gap q s d n lo hi

theorem departure (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A)
    (q : Nat) (s : Int)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int))
    (d n : Nat) (lo : 5 ≤ d) :
    run r (2*n) (finish k W A q s d) = finish k W A q s (d+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,glue,ih,depart r hr k hk big W A ok q s xl xr _ (by omega),Nat.add_assoc]

/-- A whole memory operation with common initial and final cuts.
The input lead can be as long as Q diagonal steps. The reply lead can
have arbitrary length. Slot zero obeys the same equations. -/
theorem slotGap (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W A : Stream) (ok : AllowedGap W A)
    (q : Nat) (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int))
    (d e : Nat) (hd : 4 ≤ d) (hi : d ≤ 2^k) (he : 5 ≤ e) :
    run r (2*(d+e)) (start k W A q s d) = finish k W A q s e := by
  have a := approachGap r hr k hk big W A ok q s 4 (d-4) (by decide) (by omega)
  have b := departure r hr k hk big W A ok q s xl xr 5 (e-5) (by decide)
  rw [show 4+(d-4)=d by omega] at a
  rw [show 5+(e-5)=e by omega] at b
  rw [show 2*(d+e)=2*(d-4)+(18+2*(e-5)) by omega,glue,a,glue,
    center r hr k hk big W A ok q s hs xl xr,b]

theorem slot (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W A : Stream) (ok : Allowed W A)
    (q : Nat) (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int))
    (d e : Nat) (hd : 4 ≤ d) (hi : d ≤ 2^k) (he : 5 ≤ e) :
    run r (2*(d+e)) (start k W A q s d) = finish k W A q s e :=
  slotGap r hr k hk big W A ok.gap q s hs xl xr d e hd hi he

def film (r k : Nat) (W A : Stream) (q : Nat) (s : Int) (d t : Nat) :=
  run r (2*t) (start k W A q s d)

def cut (r k : Nat) (W A : Stream) (q : Nat) (s : Int) (d t : Nat) :
    Cut 2 (Gate.run r 2) (film r k W A q s d t) (film r k W A q s d (t+1)) :=
  Gate.Assembly.singleton (by unfold film; rw [Nat.mul_succ,glue])

theorem film_start (r k : Nat) (W A : Stream) (q : Nat) (s : Int) (d : Nat) :
    film r k W A q s d 0 = start k W A q s d := rfl

theorem film_end (r : Nat) (hr : r ∈ [453,461]) (k : Nat) (hk : 2 ≤ k)
    (big : 32 ≤ 2^k) (W A : Stream) (ok : Allowed W A)
    (q : Nat) (s : Int) (hs : s%4=0)
    (xl : 1-(↑(2^k : Nat) : Int)<s-16) (xr : s+16<(↑(2^k : Nat) : Int))
    (d e : Nat) (hd : 4 ≤ d) (hi : d ≤ 2^k) (he : 5 ≤ e) :
    film r k W A q s d (d+e) = finish k W A q s e :=
  slot r hr k hk big W A ok q s hs xl xr d e hd hi he

theorem initial (k : Nat) (W A : Stream) (ok : Allowed W A) (s : Int) (d : Nat) :
    start k W A 0 s d = pair (-(d:Int)) (W 0) := by
  unfold start inbound
  rw [waiting_zero,ok.1,beam_off,blank_join,join_blank]

theorem finite (k : Nat) (W A : Stream) (ok : Allowed W A) (s : Int) (d : Nat) :
    Bounded (start k W A 0 s d) := by
  rw [initial k W A ok]
  refine ⟨50 + 2*d,?_⟩
  intro x y far
  cases b : pair (-(d:Int)) (W 0) x y
  · rfl
  have h := pair_support _ _ _ _ b
  unfold Gate.dist at far
  omega

#print axioms slotGap
#print axioms slot
#print axioms cut
#print axioms finite
end CA.Echo.Port.Lead
