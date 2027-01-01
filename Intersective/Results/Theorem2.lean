import Intersective.PowerUpper

/-! # Theorem 2 · A degree-dependent saving under strong symmetry (§8) -/
noncomputable section
open Filter Polynomial Real
open scoped Classical
namespace Intersective.Paper

theorem theorem_2 {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hs : SeriesStrongSymmetry h) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      delta (values h) N ≤ A * (N:ℝ)^(-(1 / (32 * (h.natDegree:ℝ)^4))) :=
  strong_upper hk hs

end Intersective.Paper
