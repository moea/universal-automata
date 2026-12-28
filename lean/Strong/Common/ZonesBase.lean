import Std
namespace CA.Fabric.Path.Zones
structure Box where
  x : Nat
  y : Nat
  r : Nat
  t : Nat

def Box.misses (a b : Box) :=
  a.r < b.x || b.r < a.x || a.t < b.y || b.t < a.y

def Box.encloses (a b : Box) :=
  a.x ≤ b.x && a.y ≤ b.y && b.r ≤ a.r && b.t ≤ a.t

inductive Index
  | endpt (i : Nat)
  | fork (l : Box) (a : Index) (r : Box) (b : Index)

def Index.admits (i : Nat) (q : Box) : Index → Bool
  | .endpt j => i==j
  | .fork l a r b =>
    (q.misses l || a.admits i q) && (q.misses r || b.admits i q)

def Index.holds (i : Nat) (q : Box) : Index → Bool
  | .endpt j => i==j
  | .fork l a r b =>
    (l.encloses q && a.holds i q) || (r.encloses q && b.holds i q)

theorem order {t : Index} {i j : Nat} {p q : Box} (ha : t.admits i p=true)
    (hb : t.holds j q=true) (ne : i≠j) : p.misses q=true := by
  induction t with
  | endpt k =>
    simp only [Index.holds,Index.admits,beq_iff_eq] at ha hb
    exact (ne (ha.trans hb.symm)).elim
  | fork l a r b left right =>
    simp only [Index.holds,Index.admits,Bool.or_eq_true,Bool.and_eq_true] at ha hb
    rcases hb with ⟨h,u⟩|⟨h,u⟩
    · rcases ha.1 with m|m
      · simp only [Box.misses,Box.encloses,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at m h ⊢
        omega
      · exact left m u
    · rcases ha.2 with m|m
      · simp only [Box.misses,Box.encloses,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at m h ⊢
        omega
      · exact right m u

end CA.Fabric.Path.Zones
