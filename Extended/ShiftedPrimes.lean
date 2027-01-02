import Extended.Dirichlet
import Extended.Principal
import Intersective.PrimePrimitiveDirichlet
import Intersective.PrimeBH
import Intersective.PrimeUpper

/-! # Section 11. Theorem 4 on shifted primes under GRH

Here GRH is the statement about zeros of the Dirichlet L-functions in
the open right half-plane, with the pole of the principal character
excluded. It is the only hypothesis of the analytic argument.
-/

noncomputable section
open Filter Real
namespace Intersective.Shifted

/-- The same finite family of zeros works at every endpoint. -/
theorem explicit_of_grh (h : TauCeti.GRH) : ExplicitInput :=
  explicit_of_cases (principal_explicit_of_grh h) (dirichlet_of_grh h)

/-- The Baker–Harman bound used in the Lean proof of (7). -/
theorem bakerHarman_of_grh (h : TauCeti.GRH) : BakerHarman :=
  bakerHarman_of_explicit (explicit_of_grh h)

/-- Equation (7) in Appendix B. The manuscript uses Theorem B.1 here. -/
theorem smoothed_of_grh (h : TauCeti.GRH) : SmoothedCharacter :=
  smoothedCharacter_of_bakerHarman (bakerHarman_of_grh h)

/-- Lemma 11.1. The two estimates for the weighted exponential sum. -/
theorem arcs_of_grh (h : TauCeti.GRH) : MajorEstimate ∧ MinorEstimate :=
  ⟨major_estimate (smoothed_of_grh h),minor_estimate (smoothed_of_grh h)⟩

/-- The shifted-prime estimate with the exact H and V of Section 11. -/
theorem shifted_of_grh (h : TauCeti.GRH) : ShiftedBound :=
  shifted_of_arcs (arcs_of_grh h).1 (arcs_of_grh h).2

end Intersective.Shifted

namespace Intersective

/-- For every positive ε the bound holds for all sufficiently large N. -/
theorem shifted_primes (h : TauCeti.GRH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, delta Shifted.primes N ≤ (N:ℝ)^(-(1/7:ℝ)+ε) :=
  Shifted.shifted_of_grh h ε hε

/-- Corollary 1.3(iv). Forbidden differences for shifted primes. -/
theorem shifted_prime_differences (h : TauCeti.GRH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (D Shifted.primes N : ℝ) ≤ (N:ℝ)^(6/7+ε) :=
  (Shifted.shifted_of_grh h).differences hε

end Intersective
