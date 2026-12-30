/-
Universality of the street automaton via the two-wave layout. The alternative clock layout
uses the same crossing lemma independently in Universal.Clock.
-/
import Universal.CrossingBlocks
import Universal.Radius
namespace CA

/-- Cost of the two-wave construction, measured in cells and steps of U. -/
theorem planar_vn_exact {n : Nat} (hn : 0 < n) (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n) :
    Runs (Street Planar.out).step (VN f).step (13 * (half n : Nat)) (21 * period n) :=
  blocks13_exact.trans (street_vn_exact hn f)

theorem planar_binary_exact (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2) :
    Runs (Street Planar.out).step (VN f).step 650 4200 :=
  planar_vn_exact (n := 2) (by decide) f

/-- Arbitrary offsets cost r ticks of the cross rule on Q states. -/
theorem planar_exact {n : Nat} (hn : 0 < n) (B : Automaton (Fin n)) :
    let r := Route.radius B.nbhd
    let Q := n + (r-1) * n ^ B.nbhd.length
    Runs (Street Planar.out).step B.step (13 * (half Q : Nat)) (21 * period Q * r) := by
  let k := Route.radius B.nbhd - 1
  let a := Route.alphabet B k (Coded.fin n)
  have pos : 0 < a.m := by simp only [a, Route.size, Coded.fin]; omega
  have h := (planar_vn_exact pos _).trans ((a.runs _).trans (Route.runs B k (Route.radius_bound _)))
  have hk : k + 1 = Route.radius B.nbhd := by have := Route.radius_pos B.nbhd; omega
  simpa only [Int.mul_one, Nat.one_mul, hk, a, Route.size, Coded.fin] using h

#print axioms planar_exact

/-- **Theorem 4.** U is intrinsically universal. -/
theorem planar_street_universal : IntrinsicallyUniversal (Street Planar.out) := street_universal.of_simulates planar_simulates_full

#print axioms planar_binary_exact
#print axioms planar_street_universal
end CA
