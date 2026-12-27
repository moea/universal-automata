/-
Theorem C via the more economical two-wave layout. The alternative clock layout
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
    Runs (Street Planar.out).step (VN f).step 1274 8232 :=
  planar_vn_exact (n := 2) (by decide) f

/-- **Theorem C.** U is intrinsically universal. -/
theorem planar_universal : IntrinsicallyUniversal (Street Planar.out) := street_universal.of_simulates planar_simulates_full

#print axioms planar_binary_exact
#print axioms planar_universal
end CA
