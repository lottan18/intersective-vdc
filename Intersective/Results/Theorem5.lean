import Extended.ShiftedPrimes

/-! # Theorem 5 · The shifted-prime upper bound under GRH (§10.1) -/
noncomputable section
open Filter Polynomial Real
open scoped Classical
namespace Intersective.Paper

theorem theorem_5 (h : TauCeti.GRH) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, delta {z | ∃ p : ℕ, p.Prime ∧ z = (p : ℤ)-1} N ≤
      (N:ℝ)^(-(1/7:ℝ)+ε) :=
  shifted_primes h ε he

end Intersective.Paper
