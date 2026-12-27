/- Each integer time before delivery selects a unique location and a legal next step. -/
import Universal.Clock.Separate
namespace CA.Clock
set_option maxHeartbeats 2400000
variable {n t s : Int} {e f : Cable} {i j : Nat} {p q : Pt}

def go (p : Pt) (b : Bool) : Pt :=
  if b then (p.1, p.2 + speed b p) else (p.1 + speed b p, p.2)

theorem par_ext {b : Bool} (x : par b p = par b q) (y : perp b p = perp b q) :
    p = q := by cases b <;> apply Prod.ext <;> first | exact x | exact y

theorem On.left (a : On n e i (tm n e i) p) : p = pt n e i :=
  par_ext (b := vert i) (by simpa using a.atPos) a.track

theorem On.right (he : Fits n e) (a : On n e i (tm n e (i+1)) p) :
    p = pt n e (i+1) := by
  apply par_ext (b := vert i)
  · have k := a.atPos; rw [tm] at k
    unfold len dir at k
    split at k <;> omega
  · exact a.track.trans (he.leg i a.ix).1

theorem interval (he : Fits n e) (ht : 0 ≤ t) (lt : t < delay n) :
    ∃ i, i < 12 ∧ tm n e i ≤ t ∧ t < tm n e (i+1) := by
  suffices ∀ j : Nat, t < tm n e j → ∃ i, i < j ∧ tm n e i ≤ t ∧ t < tm n e (i+1) from
    this 12 (he.total.symm ▸ lt)
  intro j
  induction j with
  | zero => simp [tm]; omega
  | succ j ih =>
    intro hj
    by_cases h : t < tm n e j
    · obtain ⟨i,a,b,c⟩ := ih h; exact ⟨i, by omega,b,c⟩
    · exact ⟨j, by omega, by omega,hj⟩

theorem span (he : Fits n e) (ht : 0 ≤ t) (lt : t < delay n) :
    ∃ i p, On n e i t p ∧ On n e i (t+1) (go p (vert i)) := by
  obtain ⟨i,hi,l,r⟩ := interval he ht lt
  have hh := (he.leg i hi).2.1
  have pos : 0 < len n e i := by rw [tm] at r; omega
  let z := par (vert i) (pt n e i) + dir i * (t - tm n e i)
  let p : Pt := if vert i then (line n e i,z) else (z,line n e i)
  have a : On n e i t p := by
    refine ⟨hi,pos,l,by omega,?_,?_⟩ <;> simp only [p,z] <;> cases h : vert i <;> rfl
  refine ⟨i,p,a,hi,pos,by omega,by omega,?_,?_⟩
  · rw [← a.track]; cases h : vert i <;> rfl
  · have k : speed (vert i) p = dir i := by rw [← hh]; unfold speed; rw [a.track]; rfl
    have b : par (vert i) (go p (vert i)) = par (vert i) p + speed (vert i) p := by
      cases h : vert i <;> rfl
    rw [b, k, a.atPos]; unfold dir; split <;> omega

theorem monotone (he : Fits n e) {a b : Nat} (hab : a ≤ b) (hb : b ≤ 12) :
    tm n e a ≤ tm n e b := by
  induction b with
  | zero => rw [show a=0 by omega]; exact Int.le_refl _
  | succ b ih =>
    by_cases e' : a = b+1
    · rw [e']; exact Int.le_refl _
    · have := ih (by omega) (by omega)
      have := (he.leg b (by omega)).2.2.1
      rw [tm]; omega

def travel (n : Int) (e : Cable) : Pt :=
  (move n e.dx + anchor n e.dst, move n e.dy + anchor n (-e.dst))

theorem On.origin (he : Fits n e) (a : On n e i 0 p) :
    p = station n e.src ∧ vert i = e.send := by
  have ai := a.ix
  have lo := a.lo
  have ll := monotone he (Nat.zero_le i) (by omega)
  rw [tm] at ll
  have it : tm n e i = 0 := by omega
  have y : p = pt n e i := On.left (by rw [it]; exact a)
  by_cases l : i=0
  · subst i; exact ⟨y,(source4 a).1.symm⟩
  have h := monotone he (show 1 ≤ i by omega) (by omega)
  have r := (he.leg 0 (by decide)).2.2
  rw [tm,tm] at h
  have k := r.2.2 (by omega)
  have k' : e.send=false := by grind
  have m : i=1 := by
    apply Classical.byContradiction; intro z
    have h' := monotone he (show 2 ≤ i by omega) (by omega)
    have d := (he.leg 1 (by decide)).2.2
    rw [tm,tm,tm] at h'
    have := d.2.2 (by omega); omega
  rw [y,m]; simp [pt,station,xs,ys,k',vert]

theorem On.dest (he : Fits n e) (a : On n e i (delay n) p) :
    p = travel n e ∧ vert i = e.recv := by
  have ai := a.ix
  have u := a.hi
  have l := monotone he (show i+1 ≤ 12 by omega) (by omega)
  have tt := he.total
  have it : tm n e (i+1) = delay n := by omega
  have y : p = pt n e (i+1) := On.right he (by rw [it]; exact a)
  by_cases m : i=11
  · subst i; exact ⟨y,(endlen he a).1.symm⟩
  have h := monotone he (show i+1 ≤ 11 by omega) (by omega)
  have r := (he.leg 11 (by decide)).2.2
  rw [tm] at tt
  have k := r.2.2 (by omega)
  have k' : e.recv=true := by grind
  have m' : i=10 := by
    apply Classical.byContradiction; intro z
    have h' := monotone he (show i+1 ≤ 10 by omega) (by omega)
    have d := (he.leg 10 (by decide)).2.2
    rw [tm] at tt
    have := d.2.2 (by omega); omega
  rw [y,m']; simp [pt,travel,xs,ys,k',vert]

theorem On.unique (he : Fits n e) (a : On n e i t p) (b : On n e j t q) : p=q := by
  suffices ∀ i j p q, i ≤ j → On n e i t p → On n e j t q → p=q by
    rcases Nat.le_total i j with h|h
    · exact this i j p q h a b
    · exact (this j i q p h b a).symm
  intro k l x y kl ac bc
  by_cases m : k=l
  · subst k
    exact par_ext (ac.atPos.trans bc.atPos.symm) (ac.track.trans bc.track.symm)
  have l0 := bc.ix
  have l1 := ac.hi
  have l2 := bc.lo
  have l3 := monotone he (show k+1 ≤ l by omega) (by omega)
  have xx : x = pt n e (k+1) := On.right he (by rw [show tm n e (k+1) = t by omega]; exact ac)
  have yy : y = pt n e l := On.left (by rw [show tm n e l = t by omega]; exact bc)
  have : l=k+1 := by
    apply Classical.byContradiction; intro h
    have g := monotone he (show (k+1)+1 ≤ l by omega) (by omega)
    have d := (he.leg (k+1) (by omega)).2.2
    rw [tm] at g
    have := d.2.2 (by omega); omega
  rw [xx,yy,this]

theorem Compatible.refl (e : Cable) : Compatible e e :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
end CA.Clock
