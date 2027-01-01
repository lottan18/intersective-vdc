import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-!
Definitions for Theorem 3 of *On the van der Corput property for intersective polynomials*.
The height is the largest absolute value among the integer coefficients.
-/

open Polynomial
namespace Intersective.Counting

def IsIntersective (f : ℤ[X]) : Prop :=
  ∀ q : ℕ, 0 < q → ∃ n : ℤ, (q : ℤ) ∣ f.eval n

/-- Separability after extending scalars to the complex numbers. -/
def IsSimple (f : ℤ[X]) : Prop :=
  (f.map (Int.castRingHom ℂ)).Separable

def HeightLE (f : ℤ[X]) (H : ℕ) : Prop :=
  ∀ i : ℕ, (f.coeff i).natAbs ≤ H

end Intersective.Counting
