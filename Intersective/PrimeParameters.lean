import Intersective.PrimeSum
import Intersective.PrimeCRTReduction

/-! # The cutoffs, main term and smoothed character estimate in Appendix B

The real parameter V enters the arc widths unchanged. Its floor is used
only as the endpoint of sums indexed by positive integers.
-/

noncomputable section
open Finset Filter Real
open scoped Classical
namespace Intersective.Shifted

def height (N : ℕ) : ℝ := (⌊(N:ℝ) / Real.log N ^ 2⌋₊ : ℝ)

def limit (H : ℝ) : ℝ := H ^ (1/7 : ℝ)

def integral (H η : ℝ) : ℂ := H / (1 - 2 * (Real.pi : ℂ) * Complex.I * H * η)

def Major (H θ : ℝ) : Prop :=
  ∃ (a : ℤ) (q : ℕ), 0 < q ∧ a.natAbs.Coprime q ∧
    (q:ℝ) * (1 + H * |θ - a/(q:ℝ)|) ≤ limit H ^ 2

def SmoothedCharacter : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 0 < M →
    (M:ℝ) ≤ (N:ℝ)^(2/3:ℝ) → ∀ η : ℝ, |η| ≤ (N:ℝ)^(-(1/2:ℝ)) →
    ∀ χ : DirichletCharacter ℂ M,
    ‖(∑ n ∈ range (N+1), term (height N) η n * χ n) -
      (if χ = 1 then integral (height N) η else 0)‖ ≤
      (height N)^(1/2+ε) * Real.sqrt (1+height N * |η|)

end Intersective.Shifted
