import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Square-frequency witnesses as in the supplied Fan–Lott archive. -/

noncomputable section
open scoped BigOperators

namespace Squares

/-- A real cosine polynomial with positive square frequencies at most `X²`. -/
def squarePolynomial (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a₀ + ∑ n ∈ Finset.Icc 1 X, a n * Real.cos (2 * Real.pi * (n : ℝ)^2 * θ)

/-- The exact positivity and normalization conditions in the manuscript. -/
def IsSquareWitness (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) : Prop :=
  (∀ θ : ℝ, 0 ≤ squarePolynomial X a₀ a θ) ∧
  squarePolynomial X a₀ a 0 = 1

@[simp] theorem squarePolynomial_zero (X : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) :
    squarePolynomial X a₀ a 0 = a₀ + ∑ n ∈ Finset.Icc 1 X, a n := by
  simp [squarePolynomial]

end Squares
