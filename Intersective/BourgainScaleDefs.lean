import Intersective.QuasiMinorDefs

/-! # Weyl sums at the critical moment, prior to taking roots -/
noncomputable section
open Polynomial Finset
namespace Intersective

def BourgainRaw (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ (P : ℝ[X]), P.natDegree ≤ d+1 →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → p.natAbs.Coprime q →
      |P.coeff (d+1) - (p:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 → ∀ N : ℕ, 1 ≤ N →
      (N:ℝ) * ‖∑ j ∈ range N, quasiPhase (P.eval (j:ℝ))‖ ^ (d*(d+1)) ≤
        A * (N:ℝ)^((d:ℝ)^2+ε) * ((N:ℝ) +
          2 * ((D * (N:ℝ)^d / q + 1) * (3 * (N:ℝ) + (q:ℝ)*(1 + Real.log (q:ℝ)))))

end Intersective
