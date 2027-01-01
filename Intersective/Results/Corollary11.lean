import Intersective.Results.Theorem2

/-! # Corollary 1.1 · Squarefree intersective polynomials (§8) -/
noncomputable section
open Filter Polynomial Real
open scoped Classical
namespace Intersective.Paper

theorem corollary_1_1 {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (hs : (h.map (Int.castRingHom ℂ)).Separable) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      delta (values h) N ≤ A * (N:ℝ)^(-(1 / (32 * (h.natDegree:ℝ)^4))) :=
  theorem_2 hk (squarefree_series_strong hi hs)

end Intersective.Paper
