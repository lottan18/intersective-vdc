import Intersective.Factors

/-! ## The local and global symmetry conditions from the introduction -/
open Polynomial
namespace Intersective

/-- At p the two expansions have opposite first nonzero coefficients.
The scalars are required to be nonzero, even when they are divisible by p.
The positive exponents imply vanishing at the chosen centers. -/
def SymmetricAt (h : ℤ[X]) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ z₁ z₂ u₁ u₂ c : ℤ_[p], u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ c ≠ 0 ∧
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ 0 < k₂ ∧ ∃ P₁ P₂ : ℤ_[p][X],
      aeval (C z₁ + C u₁ * X) h = C c * X^k₁ + X^(k₁+1) * P₁ ∧
      aeval (C z₂ + C u₂ * X) h = -(C c * X^k₂) + X^(k₂+1) * P₂

def IsBad (h : ℤ[X]) (p : ℕ) := ∃ hp : Fact p.Prime, ¬ @SymmetricAt h p hp

def Symmetry (h : ℤ[X]) : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], N < p → SymmetricAt h p

def StrongSymmetry (h : ℤ[X]) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], SymmetricAt h p

theorem StrongSymmetry.symmetry {h : ℤ[X]} (hs : StrongSymmetry h) : Symmetry h :=
  ⟨0, fun p _ _ => hs p⟩

end Intersective
