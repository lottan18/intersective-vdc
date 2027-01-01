import Intersective.PrimeCRTBakerHarman

/-! # Appendix B. Removing higher prime powers

The weighted difference is bounded by ψ(N)−ϑ(N). We use Mathlib's
Chebyshev bound on this difference, which also gives the claimed
O(√N log N) error.
-/

noncomputable section
open Finset Real Chebyshev
namespace Intersective.Shifted

variable {M : ℕ}

theorem Λ'_le_vonMangoldt (n : ℕ) :
    Λ' n ≤ ArithmeticFunction.vonMangoldt n := by
  rw [Λ']
  split
  next hn => exact (ArithmeticFunction.vonMangoldt_apply_prime hn).symm.le
  next _ => exact ArithmeticFunction.vonMangoldt_nonneg

/-- The phase rotation agrees with shifting n to n−1. -/
theorem term_char_eq (χ : DirichletCharacter ℂ M) (H η : ℝ) (n : ℕ) :
    term H η n * χ n =
      damping H η n * ((Λ' n : ℂ) * χ n * quasiPhase (η*n)) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst n
    simp [term, Λ']
  have hη : η * ((n-1 : ℕ) : ℝ) = -η + η * n := by
    rw [Nat.cast_sub h, Nat.cast_one]
    ring
  rw [term, hη, quasiPhase_add, damping, Complex.ofReal_mul]
  ring

theorem prime_power_term_bound (χ : DirichletCharacter ℂ M) {H : ℝ} (hH : 0 < H)
    (η : ℝ) (n : ℕ) :
    ‖term H η n * χ n - damping H η n * rawTerm χ η n‖ ≤
      ArithmeticFunction.vonMangoldt n - Λ' n := by
  rw [term_char_eq, rawTerm, ← mul_sub, ← sub_mul, ← sub_mul, ← Complex.ofReal_sub,
    norm_mul, norm_mul, norm_quasiPhase, mul_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (Λ'_le_vonMangoldt n)), neg_sub]
  refine (mul_le_of_le_one_left
    (mul_nonneg (sub_nonneg.mpr (Λ'_le_vonMangoldt n)) (norm_nonneg _))
    (damping_le_one hH η (Nat.cast_nonneg n))).trans ?_
  exact mul_le_of_le_one_right (sub_nonneg.mpr (Λ'_le_vonMangoldt n)) (χ.norm_le_one _)

theorem prime_power_error (χ : DirichletCharacter ℂ M) {H : ℝ} (hH : 0 < H)
    (η : ℝ) (N : ℕ) :
    ‖(∑ n ∈ range (N+1), term H η n * χ n) - damped N H η χ‖ ≤
      psi N - theta N := by
  rw [damped, ← sum_sub_distrib, psi_eq_sum_Icc, theta_eq_sum_Icc, Nat.floor_natCast,
    Nat.range_succ_eq_Icc_zero, sum_filter, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun n _ => prime_power_term_bound χ hH η n

theorem prime_power_error_sqrt :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {M : ℕ} (χ : DirichletCharacter ℂ M) {H : ℝ}, 0 < H →
      ∀ (η : ℝ) (N : ℕ),
        ‖(∑ n ∈ range (N+1), term H η n * χ n) - damped N H η χ‖ ≤ K * Real.sqrt N := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro M χ H hH η N
  exact (prime_power_error χ hH η N).trans ((hC N).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)))

end Intersective.Shifted
