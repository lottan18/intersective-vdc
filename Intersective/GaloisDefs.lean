import Intersective.SymmetryDefs
import Mathlib.Algebra.Polynomial.HasseDeriv

/-! # Appendix F. The algebraic equation for a pair of roots

The coefficient hᵣ(z) is the value of the rth Hasse derivative at z.
-/
noncomputable section
open Polynomial Finset
namespace Intersective.Galois

def Root (h : ℤ[X]) {K : Type} [Field K] (r : ℕ) (z : K) : Prop :=
  (∀ i < r, aeval z (hasseDeriv i h) = 0) ∧ aeval z (hasseDeriv r h) ≠ 0

def Solvable (h : ℤ[X]) (K : Type) [Field K] : Prop :=
  ∃ r ∈ Icc 1 h.natDegree, ∃ s ∈ Icc 1 h.natDegree, ∃ z w t : K,
    Root h r z ∧ Root h s w ∧
    t ^ Nat.gcd r s = -(aeval z (hasseDeriv r h)) / aeval w (hasseDeriv s h)

end Intersective.Galois
