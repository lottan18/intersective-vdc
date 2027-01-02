import Intersective.QuasiCRTFactors

/-! # Section 3. The dilations for cubes and their complete sums -/
noncomputable section
open Polynomial Finset
namespace Intersective.DirectCube

theorem intersective : Counting.IsIntersective (X^3 : ℤ[X]) := by
  intro n _
  exact ⟨0, by simp⟩

theorem root (hi : Counting.IsIntersective (X^3 : ℤ[X])) (p : ℕ) [Fact p.Prime] :
    quasiRoot (X^3) hi p = 0 := by
  simpa using quasiRoot_eval (X^3) hi p

/-- The residue chosen in the general construction is always 0 for cubes. -/
@[simp] theorem residue (hi : Counting.IsIntersective (X^3 : ℤ[X])) (v : ℕ) :
    quasiResidue (X^3) hi v = 0 := by
  unfold quasiResidue
  split
  next hv =>
    have h : quasiTuple (X^3) hi v = 0 := by
      funext i
      simp [quasiTuple, root]
    simp [h]
  next => rfl

/-- The local cubic sum at dilation pʲ. -/
def S (p : ℕ) [Fact p.Prime] (a m j : ℕ) : ℂ :=
  quasiT (X ^ 3) 0 (p ^ j) a (p ^ m)

theorem sum_formula {p : ℕ} [Fact p.Prime] (a m j : ℕ) :
    S p a m j = ∑ x : ZMod (p^m),
      ZMod.stdAddChar ((a : ZMod (p^m)) * ((p : ZMod (p^m))^j*x)^3) := by
  simp [S, quasiT]

/-- Factorization before the weighted average. The sums on the right have
nonnegative real local averages at the fixed exponent σ = 1/6. -/
def Factors : Prop :=
  ∀ (hi : Counting.IsIntersective (X^3 : ℤ[X])) {a : ℤ} {q : ℕ} [NeZero q],
    a.natAbs.Coprime q →
    ∃ (J : ℕ → ℕ) (T : ℕ → ℕ → ℂ),
      (∀ p ∈ q.primeFactors, J p ≤ q.factorization p ∧
        QuasiLocal 3 3 p (q.factorization p) (J p) (T p) ∧
        (quasiStar p (J p) (T p) (1/6)).im = 0 ∧
        0 ≤ (quasiStar p (J p) (T p) (1/6)).re) ∧
      ∀ v : ℕ, 0 < v → quasiT (X^3) (quasiResidue (X^3) hi v) v a q =
        ∏ p ∈ q.primeFactors, T p (v.factorization p)

end Intersective.DirectCube
