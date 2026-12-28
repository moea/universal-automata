import ZonesBase
import HEnvelope

/-! Spatial index for a collection of routes. Only straight lines in
the time slot reserved for their own route may use shared space. Every
other leg must fit in one leaf. All legs, including those allowed in
shared space, are tested against the index.

The spatial index and the slot decoder can be arbitrary. In particular
correctness does not require a proof of the algorithm building the tree. -/
namespace CA.Fabric.Path.Zones
open Gate Trunk

def box (b : Rect) : Box :=
  ⟨(b.x0+2^180-2).toNat,(b.y0+2^180-2).toNat,
   (b.x1+2^180+2).toNat,(b.y1+2^180+2).toNat⟩

theorem separate {a b : Rect} (h : (box a).misses (box b)=true) :
    a.apart b=true ∧ b.apart a=true := by
  simp only [Box.misses,box,Bool.or_eq_true] at h
  simp only [Rect.apart,decide_eq_true_eq]
  rcases h with ((h|h)|h)|h <;> have bound := of_decide_eq_true h <;> omega

def slot (l : Leg) := (l.a.g-16)/pitch
def window (k : Nat) : Route := ⟨0,k,pitch/10-1,511+316*count,511+316*count⟩

def shared (owner : Nat → Nat) (i : Nat) (l : Leg) : Bool :=
  match l.c with
  | .line _ =>
    let p := slot l
    let start := 16+p*pitch
    p < 65536 && start ≤ l.a.g && l.a.g+l.c.duration ≤ start+(pitch/10-1) && owner p == i
  | _ => false

def test (owner : Nat → Nat) (t : Index) (i : Nat) (l : Leg) : Bool :=
  let q := box (l.box false false)
  t.admits i q && (shared owner i l || t.holds i q)

def check (owner : Nat → Nat) (t : Index) (s : Span) :=
  s.legs.all (test owner t s.bus)

theorem shared_ok {o : Nat → Nat} {i : Nat} {l : Leg} {a : Trip} (ha : l.runs a)
    (h : shared o i l=true) :
    (window (slot l)).good=true ∧ fits a (window (slot l)) 16 ∧
      o (slot l)=i ∧ l.box true true=⟨1,0,1,0⟩ := by
  have init := ha.initial
  unfold shared at h
  split at h
  next n he =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    refine ⟨?_,?_,h.2,by rw [Leg.box,he]; rfl⟩
    · apply of_decide_eq_true (p:=(window (slot l)).good=true)
      simp only [window,Route.good,h.1.1.1,true_and]
      decide +kernel
    · rw [fits,init.2.1,init.2.2]; exact ⟨h.1.1.2,h.1.2⟩
  next => contradiction

theorem checked {o : Nat → Nat} {t : Index} {x y : Span} (hx : check o t x=true)
    (hy : check o t y=true) (ne : x.bus ≠ y.bus) (f g : Nat → Bool)
    (cx : x.check=true) (cy : y.check=true)
    (a : Trip) (ha : a ∈ x.trips cx f) (b : Trip) (hb : b ∈ y.trips cy g) :
    Apart a.part b.part := by
  obtain ⟨u,hu,run⟩ := x.member cx f a ha
  obtain ⟨v,hv,got⟩ := y.member cy g b hb
  have l := List.all_eq_true.mp hx u hu
  have r := List.all_eq_true.mp hy v hv
  simp only [test,Bool.and_eq_true,Bool.or_eq_true] at l r
  rcases l.2 with sl|hl
  · rcases r.2 with sr|hr
    · obtain ⟨gu,tu,ou,fu⟩ := shared_ok run sl
      obtain ⟨gv,tv,ov,fv⟩ := shared_ok got sr
      refine run.interleaved got ?_ ?_ _ _ 16 gu gv ?_ tu tv
      · simp [fv,Rect.apart]
      · simp [fu,Rect.apart]
      · intro h
        exact ne (ou.symm.trans ((congrArg o h).trans ov))
    · exact run.apart got (separate (order l.1 hr ne)).1
  · exact run.apart got (separate (order r.1 hl (Ne.symm ne))).2

#print axioms checked
end CA.Fabric.Path.Zones
