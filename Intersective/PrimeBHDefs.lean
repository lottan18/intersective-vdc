import Intersective.PrimeCRTBakerHarman

/-! # The truncated explicit formula used in the Baker–Harman estimate

Zeros are indexed by a finite type, so repetitions account for
multiplicity. The constant term at 2 is subtracted inside each kernel.
-/

noncomputable section
open Finset Filter Real
open scoped Classical
namespace Intersective.Shifted

def ExplicitInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 0 < M →
    (M:ℝ) ≤ (N:ℝ)^(2/3:ℝ) → ∀ χ : DirichletCharacter ℂ M,
    ∃ (k : ℕ) (ρ : Fin k → ℂ),
      (∀ i, (ρ i).re = 1/2 ∧ |(ρ i).im| ≤ (N:ℝ)) ∧
      (∀ j : ℕ, ((univ.filter (fun i => ⌊|(ρ i).im|⌋₊ = j)).card : ℝ) ≤ C * log N) ∧
      ∀ X : ℝ, 2 ≤ X → X ≤ N →
        ‖(∑ n ∈ Icc 0 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) * χ n) -
          (if χ = 1 then (X:ℂ) else 0) +
          ∑ i, ((X:ℂ)^(ρ i) - (2:ℂ)^(ρ i)) / (ρ i)‖ ≤ C * (log N)^2

namespace BH

def twist (η x : ℝ) : ℂ := quasiPhase (η*x)
def ω (η : ℝ) := 2 * π * η
def freq (η : ℝ) (ρ : ℂ) (x : ℝ) : ℝ := ρ.im + ω η * x
def slope (η : ℝ) (ρ : ℂ) (x : ℝ) : ℂ := ρ + Complex.I * ω η * x
def wave (η : ℝ) (ρ : ℂ) (x : ℝ) : ℂ := twist η x * (x:ℂ)^ρ
def kernel (η : ℝ) (ρ : ℂ) (x : ℝ) : ℂ := wave η ρ x / x
def zeroIntegral (η : ℝ) (ρ : ℂ) (X : ℝ) : ℂ := ∫ t in (2:ℝ)..X, kernel η ρ t
def zeroPower (ρ : ℂ) (x : ℝ) : ℂ := ((x:ℂ)^ρ - (2:ℂ)^ρ) / ρ

end BH
end Intersective.Shifted
