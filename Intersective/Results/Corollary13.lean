import Intersective.PowerUpper
import Extended.ShiftedPrimes

/-! # Corollary 1.3 · Forbidden differences (§1 and Appendix C)

Parts (i)–(iii) are unconditional. Only part (iv) takes the GRH argument. -/
noncomputable section
open Filter Polynomial Real
open scoped Classical
namespace Intersective.Paper

theorem corollary_1_3 {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h) :
    (SeriesSymmetry h → ∃ c : ℝ, 0 < c ∧ DiffBound h c) ∧
    (SeriesStrongSymmetry h → DiffBound h (1 / (32 * (h.natDegree:ℝ)^4))) ∧
    (h.natDegree = 3 → ∃ c : ℝ, 0 < c ∧ DiffBound h c) :=
  polynomial_differences hk hi

theorem corollary_1_3_iv (h : TauCeti.GRH) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (D {z | ∃ p : ℕ, p.Prime ∧ z = (p : ℤ)-1} N : ℝ) ≤
      (N:ℝ)^(6/7+ε) :=
  shifted_prime_differences h ε he

end Intersective.Paper
