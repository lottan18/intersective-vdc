import Intersective.PrimeBHDefs
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Assembling the estimates on the Baker–Harman range -/

noncomputable section
open Real
namespace Intersective.Shifted.BH

variable {N X C η : ℝ}

private theorem low_frequency (hη : |η| ≤ 1) : |ω η| ≤ 8 * Real.sqrt |η| := by
  have hs : |η| ≤ Real.sqrt |η| := Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg η])
  rw [ω, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  exact mul_le_mul (by linarith [Real.pi_le_four]) hs (abs_nonneg _) (by norm_num)

private theorem combine_bands (hC : 0 < C) (hX : 2 ≤ X) (hL : 1 ≤ log N) (η : ℝ) :
    C * log N * (2 + 8 * (1 + log N) + 40 * (4 * Real.sqrt X * Real.sqrt |η|)) *
        Real.sqrt X ≤
      160 * C * (Real.sqrt X + X * Real.sqrt |η|) * (log N)^2 := by
  have hx : 0 < X := by linarith
  have hl : 0 < log N := by linarith
  have h₁ : (2 + 8 * (1 + log N)) * Real.sqrt X ≤ 160 * log N * Real.sqrt X :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have h₂ : 40 * (4 * Real.sqrt X * Real.sqrt |η|) * Real.sqrt X ≤
      160 * log N * (X * Real.sqrt |η|) := by
    calc
      _ = 160 * (X * Real.sqrt |η|) := by
        linear_combination (160 * Real.sqrt |η|) * Real.sq_sqrt hx.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [mul_assoc (C * log N), add_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity :
    0 ≤ C * log N)).trans_eq (by ring)

theorem combine_errors (hC : 0 < C) (hX : 2 ≤ X) (hL : 1 ≤ log N)
    (hη : |η| ≤ 1) (hNX : N^(2/3:ℝ) ≤ X) (hN : 0 < N) :
    (2 + X * |ω η|) * (C * (log N)^2) + 3 * 2 * log N +
      C * log N * (2 + 8 * (1 + log N) + 40 * (4 * Real.sqrt X * Real.sqrt |η|)) *
        Real.sqrt X ≤
      (4 * (170*C + 6)) * (Real.sqrt X + X * Real.sqrt |η|) * (log X)^2 := by
  let Y := Real.sqrt X + X * Real.sqrt |η|
  have hx : 0 < X := by linarith
  have hl : 0 < log N := by linarith
  have hsq : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have hy : 1 ≤ Y := hsq.trans (le_add_of_nonneg_right (by positivity))
  have hy' : 0 < Y := by linarith
  have hω : 2 + X * |ω η| ≤ 10 * Y := by
    unfold Y
    have ht : 0 ≤ X * Real.sqrt |η| := by positivity
    linarith [mul_le_mul_of_nonneg_left (low_frequency hη) hx.le]
  have h₁ := mul_le_mul_of_nonneg_right hω (by positivity : 0 ≤ C * (log N)^2)
  have h₂ : 3 * 2 * log N ≤ 6 * Y * (log N)^2 := by
    have hh : log N ≤ (log N)^2 := by nlinarith
    exact mul_le_mul (by linarith) hh hl.le (by positivity)
  have h₃ := combine_bands hC hX hL η
  have hlog : (log N)^2 ≤ 4 * (log X)^2 := by
    have ht := Real.log_le_log (Real.rpow_pos_of_pos hN _) hNX
    rw [Real.log_rpow hN] at ht
    have ht' : log N ≤ 2 * log X := by linarith
    exact (pow_le_pow_left₀ hl.le ht' 2).trans_eq (by ring)
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans
  calc
    _ = (170*C + 6) * Y * (log N)^2 := by unfold Y; ring
    _ ≤ (170*C + 6) * Y * (4 * (log X)^2) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by unfold Y; ring

end Intersective.Shifted.BH
