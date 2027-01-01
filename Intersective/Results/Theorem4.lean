import Intersective.PowerUpper

/-! # Theorem 4 · Every intersective cubic is strongly van der Corput (§8) -/
noncomputable section
open Filter Polynomial Real
open scoped Classical
namespace Intersective.Paper

theorem theorem_4 {h : ℤ[X]} (hd : h.natDegree = 3) (hi : Counting.IsIntersective h) :
    ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      delta (values h) N ≤ A * (N:ℝ)^(-c) :=
  cubic_upper hd hi

end Intersective.Paper
