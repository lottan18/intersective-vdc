import Intersective.ShiftArithmeticFractions
import Intersective.ShiftArithmeticRamanujan

/-! # The arithmetic part of the shifted-prime lower bound

Each squarefree denominator contributes a full copy of the coefficient
sum. Ramanujan orthogonality turns it into a sum over reduced fractions
plus the contribution from primes dividing the denominator.
-/

noncomputable section
open Finset ArithmeticFunction TauCeti
open scoped ArithmeticFunction.Moebius
namespace Intersective.Shifted

private theorem shift_phase_sum (q : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) :
    (∑ n ∈ s, (a n:ℂ) * ramanujanSum q ((n+1:ℕ):ℤ)) =
      ∑ b ∈ range q with q.Coprime b,
        Complex.exp (2 * Real.pi * Complex.I * (frac (q,b):ℂ)) *
        ∑ n ∈ s, (a n:ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * n * (frac (q,b):ℂ)) := by
  simp_rw [ramanujanSum_def, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun n _ => ?_
  rw [mul_left_comm _ (a n:ℂ), ← Complex.exp_add]
  unfold frac
  push_cast
  ring_nf

private theorem shift_sum_identity {q : ℕ} (hq : Squarefree q)
    (s : Finset ℕ) (a : ℕ → ℝ) (hs : ∀ n ∈ s, (n+1).Prime) :
    ((∑ n ∈ s, a n : ℝ) : ℂ) =
      (μ q : ℂ) * (∑ n ∈ s, (a n:ℂ) * ramanujanSum q ((n+1:ℕ):ℤ)) +
      ∑ n ∈ s with n+1 ∣ q, (a n:ℂ) * ((n+1:ℕ):ℂ) := by
  rw [Complex.ofReal_sum, mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have he := shift_ramanujan_identity hq (hs n hn)
  rw [mul_left_comm (μ q : ℂ) (a n:ℂ)]
  by_cases hd : n+1 ∣ q
  · rw [ite_eq_left hd] at he ⊢
    rw [← mul_add, he, mul_one]
  · rw [ite_eq_right hd, add_zero] at he ⊢
    rw [he, mul_one]

/-- One squarefree modulus, with the exceptional primes estimated in absolute value. -/
theorem shifted_single_denominator {q : ℕ} (hq : Squarefree q)
    (s : Finset ℕ) (a : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ n ∈ s, (n+1).Prime) (ha : ∀ n ∈ s, |a n| ≤ B) :
    |∑ n ∈ s, a n| ≤
      (∑ b ∈ range q with q.Coprime b,
        ‖∑ n ∈ s, (a n:ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * (frac (q,b):ℂ))‖) +
      (q:ℝ) * B := by
  have hm : ‖(μ q : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_eq_one_of_squarefree hq
  rw [← Real.norm_eq_abs, ← Complex.norm_real, shift_sum_identity hq s a hs]
  refine (norm_add_le _ _).trans (add_le_add ?_ (shift_error_bound hq s a B hB hs ha))
  rw [norm_mul, hm, one_mul, shift_phase_sum]
  apply norm_sum_le_of_le
  intro b _
  have hu : ‖Complex.exp (2 * Real.pi * Complex.I * (frac (q,b):ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  rw [norm_mul, hu, one_mul]

/-- The shifted-prime inequality before applying the separated kernel bound. -/
theorem shifted_arithmetic (Q : ℕ) (s : Finset ℕ) (a : ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hs : ∀ n ∈ s, (n+1).Prime) (ha : ∀ n ∈ s, |a n| ≤ B) :
    (Q:ℝ)/4 * |∑ n ∈ s, a n| ≤
      (∑ i ∈ farey Q, ‖∑ n ∈ s, (a n:ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * (frac i:ℂ))‖) + (Q:ℝ)^2 * B := by
  let F (i : ℕ × ℕ) := ‖∑ n ∈ s, (a n:ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * (frac i:ℂ))‖
  have hcard : ((sfDenoms Q).card : ℝ) ≤ Q := by
    have hc : (sfDenoms Q).card ≤ Q :=
      (card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact_mod_cast hc
  calc
    _ ≤ ((sfDenoms Q).card : ℝ) * |∑ n ∈ s, a n| :=
      mul_le_mul_of_nonneg_right (sfDenoms_card Q) (abs_nonneg _)
    _ = ∑ _q ∈ sfDenoms Q, |∑ n ∈ s, a n| := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ sfDenoms Q, ((∑ b ∈ range q with q.Coprime b, F (q,b)) + (Q:ℝ)*B) := by
      refine sum_le_sum fun q hq => ?_
      have hle : (q:ℝ) ≤ Q := by
        exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2
      exact (shifted_single_denominator (mem_filter.mp hq).2 s a B hB hs ha).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle hB))
    _ = (∑ i ∈ farey Q, F i) + ((sfDenoms Q).card:ℝ) * ((Q:ℝ)*B) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_farey]
    _ ≤ (∑ i ∈ farey Q, F i) + (Q:ℝ)^2 * B := by
      apply add_le_add_right
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg _) hB)

end Intersective.Shifted
