import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! Poisson masses and the finite tail calculation, extracted from the supplied Fan–Lott development. -/
open scoped BigOperators

namespace Squares.LowerBound
/-- The real Poisson masses sum to one. -/
theorem poisson_weights_hasSum (s : ℝ) :
    HasSum (fun r : ℕ => Real.exp (-s) * s ^ r / (Nat.factorial r : ℝ)) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp s).mul_left (Real.exp (-s))
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [mul_div_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using h

/-- For a nonnegative rate these normalized masses are nonnegative. -/
theorem poisson_weight_nonneg (s : ℝ) (hs : 0 ≤ s) (r : ℕ) :
    0 ≤ Real.exp (-s) * s ^ r / (Nat.factorial r : ℝ) := by
  positivity

/-- The no-jump mass in the same distribution is exactly `exp(-s)`. -/
theorem poisson_zero_step_weight (s : ℝ) :
    Real.exp (-s) * s ^ (0 : ℕ) / (Nat.factorial 0 : ℝ) = Real.exp (-s) := by
  simp
/-- The finite exponential polynomial used on the positive real axis. -/
noncomputable def average {ι : Type*} (S : Finset ι) (a M : ι → ℝ) (a₀ s : ℝ) : ℝ :=
  a₀ + ∑ n ∈ S, a n * Real.exp (-M n * s)

/-- The late-time error estimate, conditional on the coefficient and rate
bounds. All signs and cardinality factors are checked. -/
theorem average_tail_bound {ι : Type*} (S : Finset ι) (a M : ι → ℝ)
    (a₀ m s : ℝ) (ha₀ : 0 ≤ a₀) (hs : 0 ≤ s)
    (ha : ∀ n ∈ S, |a n| ≤ 2 * a₀) (hM : ∀ n ∈ S, m ≤ M n) :
    |average S a M a₀ s - a₀| ≤
      2 * a₀ * (S.card : ℝ) * Real.exp (-m * s) := by
  simp only [average, add_sub_cancel_left]
  calc
    |∑ n ∈ S, a n * Real.exp (-M n * s)|
        ≤ ∑ n ∈ S, |a n * Real.exp (-M n * s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, 2 * a₀ * Real.exp (-m * s) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul (ha n hn)
      · apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr (hM n hn)) hs]
      · exact le_of_lt (Real.exp_pos _)
      · positivity
    _ = 2 * a₀ * (S.card : ℝ) * Real.exp (-m * s) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

/-- A small tail makes the late-time average at most twice its constant
coefficient. -/
theorem average_le_two_constant_of_small_tail {ι : Type*}
    (S : Finset ι) (a M : ι → ℝ) (a₀ m s : ℝ)
    (ha₀ : 0 ≤ a₀) (hs : 0 ≤ s)
    (ha : ∀ n ∈ S, |a n| ≤ 2 * a₀) (hM : ∀ n ∈ S, m ≤ M n)
    (htail : 2 * (S.card : ℝ) * Real.exp (-m * s) ≤ 1) :
    average S a M a₀ s ≤ 2 * a₀ := by
  have h := average_tail_bound S a M a₀ m s ha₀ hs ha hM
  have hsmall := mul_le_mul_of_nonneg_left htail ha₀
  have hupper := (abs_le.mp h).2
  nlinarith
/-- Conditional Harnack transfer. The Harnack inequality, the atom lower
bound, and the late-time bound are all explicit hypotheses. -/
theorem conditional_harnack_transfer (a₀ F₀ F₁ s₀ s₁ κ : ℝ)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hearly : Real.exp (-1) ≤ F₀)
    (hharnack : (s₀ / s₁) ^ κ * F₀ ≤ F₁)
    (hlate : F₁ ≤ 2 * a₀) :
    Real.exp (-1) / 2 * (s₀ / s₁) ^ κ ≤ a₀ := by
  have hp : 0 ≤ (s₀ / s₁) ^ κ :=
    Real.rpow_nonneg (le_of_lt (div_pos hs₀ hs₁)) κ
  have hm := mul_le_mul_of_nonneg_left hearly hp
  nlinarith

/-- The exact exponential form of the final Harnack loss when `s₀=1/K`.
This is still conditional on Harnack and the two comparison bounds. -/
theorem conditional_harnack_transfer_exponential (a₀ F₀ F₁ K s₁ κ : ℝ)
    (hK : 0 < K) (hs₁ : 0 < s₁)
    (hearly : Real.exp (-1) ≤ F₀)
    (hharnack : ((1 / K) / s₁) ^ κ * F₀ ≤ F₁)
    (hlate : F₁ ≤ 2 * a₀) :
    Real.exp (-1 - κ * Real.log (K * s₁)) / 2 ≤ a₀ := by
  have h := conditional_harnack_transfer a₀ F₀ F₁ (1 / K) s₁ κ
    (one_div_pos.mpr hK) hs₁ hearly hharnack hlate
  have hid : (1 / K) / s₁ = (K * s₁)⁻¹ := by
    field_simp [ne_of_gt hK, ne_of_gt hs₁]
  rw [hid, Real.rpow_def_of_pos (inv_pos.mpr (mul_pos hK hs₁)), Real.log_inv] at h
  have hexp : Real.exp (-1 - κ * Real.log (K * s₁)) =
      Real.exp (-1) * Real.exp (-Real.log (K * s₁) * κ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  nlinarith

end Squares.LowerBound
