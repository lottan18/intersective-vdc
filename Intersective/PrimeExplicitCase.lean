import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # The truncated explicit formula at one character

A finite list of zeros permits repetitions. All counts include multiplicity.
The basepoint 2 removes the constant of the explicit formula.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Intersective.Shifted

def RawZeros (C : ℝ) (q N k : ℕ) (ρ : Fin k → ℂ) : Prop :=
  (∀ i, (ρ i).re = 1/2 ∧ |(ρ i).im| ≤ (N:ℝ)) ∧
    ∀ j : ℕ, ((univ.filter (fun i => ⌊|(ρ i).im|⌋₊ = j)).card : ℝ) ≤
      C * log ((q:ℝ) * (j+4))

def ExplicitCase (C : ℝ) (N : ℕ) {M : ℕ} (χ : DirichletCharacter ℂ M) : Prop :=
  ∃ (k : ℕ) (ρ : Fin k → ℂ),
    (∀ i, (ρ i).re = 1/2 ∧ |(ρ i).im| ≤ (N:ℝ)) ∧
    (∀ j : ℕ, ((univ.filter (fun i => ⌊|(ρ i).im|⌋₊ = j)).card : ℝ) ≤ C * log N) ∧
    ∀ X : ℝ, 2 ≤ X → X ≤ N →
      ‖(∑ n ∈ Icc 0 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) * χ n) -
        (if χ = 1 then (X:ℂ) else 0) +
        ∑ i, ((X:ℂ)^(ρ i) - (2:ℂ)^(ρ i)) / (ρ i)‖ ≤ C * (log N)^2

end Intersective.Shifted
