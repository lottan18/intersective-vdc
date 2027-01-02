import Intersective.SymmetryDefs
import Mathlib.NumberTheory.Padics.RingHoms

/-! Appendix F. Local expansions at primes of good reduction. -/
open Polynomial
namespace Intersective

/-- The first nonzero coefficient at the root z is a p-adic unit. -/
def UnitExpansion (h : ℤ[X]) {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) : Prop :=
  ∃ (r : ℕ) (c : ℤ_[p]) (P : ℤ_[p][X]), 1 ≤ r ∧ r ≤ h.natDegree ∧ IsUnit c ∧
    aeval (C z + X) h = X^r * (C c + X * P)

/-- The residue roots lift, and every p-adic integral root has a unit
as its first nonzero Taylor coefficient. -/
structure GoodReduction (h : ℤ[X]) (p : ℕ) [Fact p.Prime] : Prop where
  lift : ∀ x : ZMod p, aeval x h = 0 →
    ∃ z : ℤ_[p], PadicInt.toZMod z = x ∧ aeval z h = 0 ∧ UnitExpansion h z
  expand : ∀ z : ℤ_[p], aeval z h = 0 → UnitExpansion h z

end Intersective
