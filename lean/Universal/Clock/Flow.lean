/- Transport any set of active signals from sending stations to receiving stations. -/
import Universal.Clock.Switch
namespace CA.Clock
set_option maxHeartbeats 1500000
variable {n t : Int} {p q z : Pt} {b : Bool} {N : Net n}

def shift (p z : Pt) : Pt := (p.1+z.1,p.2+z.2)
def Zero (n : Int) (z : Pt) := side n ∣ z.1 ∧ side n ∣ z.2

theorem Zero.same (hz : Zero n z) (p : Pt) : Same n p (shift p z) := by
  have sub (a b : Int) : a+b-a=b := by omega
  apply Same.symm; simp [Same,EqL,shift,sub]; exact hz

def back (p : Pt) (b : Bool) : Pt :=
  if b then (p.1,prev p.2 p.1) else (prev p.1 p.2,p.2)

theorem back_iff : back q b = p ↔ q = go p b := by
  obtain ⟨x,y⟩ := p; obtain ⟨u,v⟩ := q; cases b <;> simp [back,go,prev,speed,perp] <;> (repeat' first | split) <;> omega

theorem go_shift (hz : Zero n z) (p : Pt) (b : Bool) : shift (go p b) z = go (shift p z) b := by
  have x := (hz.same p).1.mod64; have y := (hz.same p).2.mod64
  cases b <;> simp [go,shift,speed,perp] at * <;> (repeat' first | split) <;> omega

abbrev Active := Cable → Pt → Prop
def Lit (N : Net n) (A : Active) (t : Int)
    (R : Int → Cable → Int → Pt → Bool → Prop) (q : Pt) (b : Bool) :=
  ∃ e z p, N.has e ∧ Zero n z ∧ A e z ∧ shift p z = q ∧ R n e t p b

theorem arrives {A : Active} (ht : 0 ≤ t) (lt : t < delay n) :
    Lit N A t Outlet (back q b) b ↔ Lit N A (t+1) Inlet q b := by
  constructor
  · rintro ⟨e,z,p,k,hz,u,eq,v⟩
    have he := N.fits k
    obtain ⟨r,a,o,i⟩ := through he ht lt
    have := out_eq he o v; subst a
    obtain ⟨_,x,_⟩ := o; obtain ⟨_,y,_⟩ := v
    have := On.unique he x y; subst r
    exact ⟨e,z,_,k,hz,u,(go_shift hz p b).trans (back_iff.mp eq.symm).symm,i⟩
  · rintro ⟨e,z,p,k,hz,u,eq,v⟩
    have he := N.fits k
    obtain ⟨r,a,o,i⟩ := through he ht lt
    have := in_eq he i v; subst a
    obtain ⟨_,x,_⟩ := i; obtain ⟨_,y,_⟩ := v
    have ee := On.unique he x y
    rw [← ee,go_shift hz] at eq
    exact ⟨e,z,r,k,hz,u,(back_iff.mpr eq.symm).symm,o⟩

open Classical in
noncomputable def bits (w : Bool → Prop) : Bits := (decide (w false), decide (w true))

theorem bits_eq {w v : Bool → Prop} (e : ∀ b, w b ↔ v b) : bits w = bits v := by
  rw [show w=v by funext b; exact propext (e b)]

theorem cross (a : Bool) (z : Bits) : logic .cross a z.1 z.2 = z := by
  cases a <;> rfl
theorem quiet (g : Gate) (a : Bool) : logic g a false false = (false,false) := by
  cases g <;> cases a <;> rfl

theorem bend_local {w v : Bool → Prop} {a : Bool}
    (m : Bool) (i : ∀ b, w b → b=a) (o : ∀ b, v b → b=(!a)) (h : w a ↔ v (!a)) :
    logic (curve m a) m (bits w).1 (bits w).2 = bits v := by
  have x : ¬w (!a) := fun z => by have := i _ z; cases a <;> contradiction
  have y : ¬v a := fun z => by have := o _ z; cases a <;> contradiction
  by_cases z : w a <;> have z2 : v (!a) ↔ w a := h.symm <;> cases a <;> cases m <;> simp_all [bits,curve] <;> rfl

variable {A : Active}
theorem junction {a : Bool} (h : Turn N q a) (ht : 0 < t) (lt : t < delay n) :
    logic (curve (even q.1 q.2) a) (even q.1 q.2)
      (bits (Lit N A t Inlet q)).1 (bits (Lit N A t Inlet q)).2 =
        bits (Lit N A t Outlet q) := by
  obtain ⟨e,s,p,b,w,ne,r⟩ := h
  have nb : b = !a := by cases a <;> cases b <;> simp_all
  have aux {f y i j} (v : Visit N f t y i j) (k : Same n y q) : i=a ∧ j=(!a) :=
    ⟨(collision w v ne (r.trans k.symm)).1,(collision w v ne (r.trans k.symm)).2.trans nb⟩
  apply bend_local
  · rintro i ⟨f,z,y,k,hz,_,eq,u⟩
    obtain ⟨j,v⟩ := visit_in k ht lt u
    exact (aux v (eq ▸ hz.same y)).1
  · rintro j ⟨f,z,y,k,hz,_,eq,u⟩
    obtain ⟨i,v⟩ := visit_out k ht lt u
    exact (aux v (eq ▸ hz.same y)).2
  · constructor
    · rintro ⟨f,z,y,k,hz,ac,eq,u⟩
      obtain ⟨j,v⟩ := visit_in k ht lt u
      exact ⟨f,z,y,k,hz,ac,eq,(aux v (eq ▸ hz.same y)).2 ▸ v.leave⟩
    · rintro ⟨f,z,y,k,hz,ac,eq,u⟩
      obtain ⟨i,v⟩ := visit_out k ht lt u
      exact ⟨f,z,y,k,hz,ac,eq,(aux v (eq ▸ hz.same y)).1 ▸ v.arrive⟩

noncomputable def flying (N : Net n) (A : Active) (t : Int) : Config Bits :=
  fun x y => bits (Lit N A t Outlet (x,y))

theorem blank {w : Bool → Prop} (h : ∀ b, ¬w b) : bits w = (false,false) := by
  simp [bits,h]

theorem fly_step (N : Net n) (A : Active) (g : Plan) (ht : 0 ≤ t) (lt : t < delay n) (x y : Int) :
    advance (program N g) (flying N A t) x y =
      let w := bits (Lit N A (t+1) Inlet (x,y))
      logic (program N g x y) (even x y) w.1 w.2 := by
  have eq : bits (fun b => Lit N A t Outlet (back (x,y) b) b) =
      bits (Lit N A (t+1) Inlet (x,y)) := bits_eq fun _ => arrives ht lt
  dsimp only
  rw [← eq]; rfl

theorem transit (N : Net n) (A : Active) (g : Plan) (ht : 0 ≤ t) (lt : t+1 < delay n) :
    advance (program N g) (flying N A t) = flying N A (t+1) := by
  funext x y
  rw [fly_step N A g ht (by omega)]
  dsimp only [flying,program]
  split
  next k =>
    have i : ∀ b, ¬ Lit N A (t+1) Inlet (x,y) b := by
      rintro b ⟨e,z,p,u,hz,_,eq,v⟩
      obtain ⟨_,w⟩ := visit_in u (by omega) lt v
      exact w.free (eq ▸ hz.same p) k
    have o : ∀ b, ¬ Lit N A (t+1) Outlet (x,y) b := by
      rintro b ⟨e,z,p,u,hz,_,eq,v⟩
      obtain ⟨_,w⟩ := visit_out u (by omega) lt v
      exact w.free (eq ▸ hz.same p) k
    rw [blank i,blank o]; exact quiet _ _
  split
  next k => exact junction k (by omega) lt
  next k =>
    split
    next l => exact junction l (by omega) lt
    next l =>
      have aux {e p a b} (w : Visit N e (t+1) p a b) (h : Same n p (x,y)) : a=b := by
        apply Classical.byContradiction; intro ne
        have j : Turn N (x,y) a := ⟨e,t+1,p,b,w,ne,h⟩
        cases a <;> contradiction
      rw [cross]; apply bits_eq
      intro b; constructor
      · rintro ⟨e,z,p,u,hz,c,eq,v⟩
        obtain ⟨a,w⟩ := visit_in u (by omega) lt v
        have := aux w (eq ▸ hz.same p); subst a
        exact ⟨e,z,p,u,hz,c,eq,w.leave⟩
      · rintro ⟨e,z,p,u,hz,c,eq,v⟩
        obtain ⟨a,w⟩ := visit_out u (by omega) lt v
        have := aux w (eq ▸ hz.same p); subst a
        exact ⟨e,z,p,u,hz,c,eq,w.arrive⟩

def sent (N : Net n) (A : Active) (q : Pt) (b : Bool) :=
  ∃ e z, N.has e ∧ Zero n z ∧ A e z ∧ shift (station n e.src) z = q ∧ e.send = b
def received (N : Net n) (A : Active) (q : Pt) (b : Bool) :=
  ∃ e z, N.has e ∧ Zero n z ∧ A e z ∧ shift (travel n e) z = q ∧ e.recv = b
noncomputable def launch (N : Net n) (A : Active) : Config Bits :=
  fun x y => bits (sent N A (x,y))
noncomputable def collect (N : Net n) (A : Active) (g : Plan) : Config Bits :=
  fun x y =>
    let w := bits (received N A (x,y))
    logic (g x y) (even x y) w.1 w.2

theorem start_eq (N : Net n) (A : Active) : launch N A = flying N A 0 := by
  funext x y; apply bits_eq; intro b; constructor
  · rintro ⟨e,z,k,hz,u,eq,rfl⟩
    have he := N.fits k
    obtain ⟨p,a,o,_⟩ := through he (Int.le_refl 0) (by have := he.pos; unfold delay side; omega)
    obtain ⟨i,w,_,rfl⟩ := id o
    obtain ⟨rfl,h⟩ := On.origin he w
    exact ⟨e,z,_,k,hz,u,eq,h ▸ o⟩
  · rintro ⟨e,z,p,k,hz,u,eq,i,w,_,rfl⟩
    obtain ⟨rfl,h⟩ := On.origin (N.fits k) w
    exact ⟨e,z,k,hz,u,eq,h.symm⟩

theorem end_eq (N : Net n) (A : Active) (q : Pt) :
    bits (Lit N A (delay n) Inlet q) = bits (received N A q) := by
  apply bits_eq; intro b; constructor
  · rintro ⟨e,z,p,k,hz,u,eq,i,w,_,rfl⟩
    obtain ⟨rfl,h⟩ := On.dest (N.fits k) w
    exact ⟨e,z,k,hz,u,eq,h.symm⟩
  · rintro ⟨e,z,k,hz,u,eq,rfl⟩
    have he := N.fits k
    obtain ⟨p,a,_,i⟩ := through he (by have := he.pos; unfold delay side; omega : 0 ≤ delay n-1) (by omega)
    rw [show delay n-1+1=delay n by omega] at i
    obtain ⟨_,w,_,rfl⟩ := id i
    obtain ⟨eqp,h⟩ := On.dest he w
    rw [eqp,h] at i
    exact ⟨e,z,_,k,hz,u,eq,i⟩

theorem travel_same (n : Int) (e : Cable) : Same n (station n e.dst) (travel n e) := by
  have m (d x : Int) : EqL n (move n d+x) x := by
    unfold EqL; rw [Int.add_sub_cancel]; unfold move; (repeat' first | split) <;> simp
  exact Same.symm ⟨m _ _,m _ _⟩

theorem receive_node (h : received N A q b) : Node n q := by
  obtain ⟨e,z,k,hz,_,rfl,_⟩ := h
  exact ⟨e.dst,(N.fits k).stop,(travel_same n e).trans (hz.same _)⟩

theorem iter_last {S : Type} (f : S → S) (k : Nat) (x : S) :
    iter f (k+1) x = f (iter f k x) := by rw [iter_add]; rfl

theorem delivery (hn : 0 < n) (N : Net n) (A : Active) (g : Plan) :
    iter (advance (program N g)) (delay n).toNat (launch N A) = collect N A g := by
  have pos : 0 < delay n := by unfold delay side; omega
  have run (k : Nat) (hk : (k : Int) < delay n) :
      iter (advance (program N g)) k (launch N A) = flying N A k := by
    induction k with
    | zero => exact start_eq _ _
    | succ k ih =>
      rw [iter_last,ih (by omega),Int.natCast_succ]
      exact transit _ _ _ (by omega) (by omega)
  generalize hh : (delay n).toNat = k
  cases k with
  | zero => omega
  | succ k =>
    rw [iter_last,run k (by omega)]
    funext x y
    rw [fly_step N A g (by omega) (by omega)]
    dsimp only [collect]
    rw [show (k : Int)+1=delay n by omega,end_eq]
    by_cases h : Node n (x,y)
    · simp [program,h]
    · have z : ∀ b, ¬ received N A (x,y) b := fun _ k => h (receive_node k)
      rw [blank z]; exact (quiet _ _).trans (quiet _ _).symm

#print axioms delivery
end CA.Clock
