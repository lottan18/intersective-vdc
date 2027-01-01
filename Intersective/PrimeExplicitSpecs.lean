import Intersective.PrimeExplicitCase

/-! # Principal and nonprincipal inputs to the explicit formula

For a primitive nonprincipal character the half jump and the two
logarithmic terms are kept as in the truncated Dirichlet formula.
The term with the distance to another prime power is bounded above
by log x. We only need the formula at height T = N.
-/
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Intersective.Shifted

def PrincipalExplicitInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ExplicitCase C N (1 : DirichletCharacter ℂ 1)

def halfTwist {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  let ψ := ∑ n ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) * χ n
  if (⌊x⌋₊ : ℝ) = x ∧ 1 ≤ ⌊x⌋₊ then
    ψ - (1/2:ℂ) * (ArithmeticFunction.vonMangoldt ⌊x⌋₊ : ℂ) * χ ⌊x⌋₊
  else ψ

def DirichletExplicitInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → χ ≠ 1 → ∀ N : ℕ, 2 ≤ N →
      ∃ (k : ℕ) (ρ : Fin k → ℂ) (c : ℂ), RawZeros C q N k ρ ∧
        ∀ x : ℝ, 2 ≤ x → x ≤ N →
          ‖halfTwist x χ -
            (-(∑ i, (x:ℂ)^(ρ i) / (ρ i)) -
              (1/2:ℂ) * (log (x - 1) : ℂ) -
              (1/2:ℂ) * χ (-1) * (log (x + 1) : ℂ) + c)‖ ≤
            C * (log x + x/N * (log ((q:ℝ) * N * x)) ^ 2)

end Intersective.Shifted
