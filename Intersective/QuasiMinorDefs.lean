import Intersective.QuasiMajorDefs

/-! # Appendix A. The major arcs and the Weyl inequality used on their complement

The arc definition uses all numerator representatives on the real line.
The Weyl inequality is Bourgain's estimate with j = k, written for a
polynomial including its constant term and on a translated interval.
-/

noncomputable section
open Polynomial Finset

namespace Intersective

def quasiMajorArc (h : ℤ[X]) (X θ : ℝ) : Prop :=
  ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ a.natAbs.Coprime q ∧
    (q:ℝ) ≤ (h.leadingCoeff:ℝ) * X^(2/3:ℝ) ∧
    (q:ℝ) * |θ - a/(q:ℝ)| * X^h.natDegree ≤ X^(2/3:ℝ)

def BourgainWeyl (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (P : ℝ[X]), P.natDegree ≤ k →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → p.natAbs.Coprime q →
      |P.coeff k - (p:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 → ∀ N : ℕ, 1 ≤ N →
      ‖∑ j ∈ range N, quasiPhase (P.eval (j:ℝ))‖ ≤
        C * (N:ℝ)^(1+ε) *
          (1/(q:ℝ) + 1/(N:ℝ) + (q:ℝ)/(N:ℝ)^k) ^ (1/((k:ℝ)*(k-1)))

end Intersective
