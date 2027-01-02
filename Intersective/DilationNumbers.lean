import Intersective.DilationScale
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 3. The first square dilation divisible by five

To distinguish two consecutive integer values of N, we need a few
extra decimal places. We bound log N using log 2 and log(2^47/N).
Both estimates below use the explicit remainder in the power series for
log(1-x). Only rational arithmetic is needed to check them.
-/
noncomputable section
open Real Finset
namespace Intersective.SquareDilation

set_option maxHeartbeats 1200000 in
private theorem log_two :
    0.693147180559945309 < log 2 ∧ log 2 < 0.693147180559945310 := by
  have h := abs_log_sub_add_sum_range_le (by norm_num : |(1:ℝ)/2| < 1) 64
  rw [show 1-(1:ℝ)/2 = 2⁻¹ by norm_num, log_inv] at h
  norm_num1 at h
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

set_option maxHeartbeats 1200000 in
private theorem log_lower : 32.72743396994368 < log 163434590798496 := by
  have h := abs_log_sub_add_sum_range_le
    (by norm_num : |1-(2:ℝ)^47 / 163434590798496| < 1) 20
  rw [sub_sub_cancel,log_div (by norm_num) (by norm_num),log_pow] at h
  norm_num1 at h
  linarith [(abs_le.mp h).2, log_two.1]

set_option maxHeartbeats 1200000 in
private theorem log_upper : log 163434590798497 < 32.72743396994369 := by
  have h := abs_log_sub_add_sum_range_le
    (by norm_num : |1-(2:ℝ)^47 / 163434590798497| < 1) 20
  rw [sub_sub_cancel,log_div (by norm_num) (by norm_num),log_pow] at h
  norm_num1 at h
  linarith [(abs_le.mp h).1, log_two.2]

private theorem below : H 163434590798496 < 5^8 := by
  unfold H
  rw [div_lt_iff₀ (log_pos (by norm_num))]
  push_cast
  refine lt_trans (b:=(5:ℝ)^8 * 32.72743396994368) ?_ (mul_lt_mul_of_pos_left log_lower (by norm_num))
  exact (sqrt_lt' (by norm_num)).mpr (by norm_num)

private theorem above : (5:ℝ)^8 ≤ H 163434590798497 := by
  unfold H
  rw [le_div_iff₀ (log_pos (by norm_num))]
  push_cast
  refine (mul_le_mul_of_nonneg_left log_upper.le (by norm_num : 0 ≤ (5:ℝ)^8)).trans ?_
  exact (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem log_large {N : ℕ} (hn : 8 ≤ N) : 2 ≤ log N := by
  have he : log (8:ℝ) = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
    norm_num
  refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ)<8) (by exact_mod_cast hn))
  linarith [log_two.1]

/-- The function √N / log N increases for N ≥ 8. -/
private theorem mono {N M : ℕ} (hn : 8 ≤ N) (hm : N ≤ M) : H N ≤ H M := by
  have h1 : 2 ≤ log N := log_large hn
  have h2 : 2 ≤ log M := log_large (hn.trans hm)
  have hn0 : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 1 ≤ √(M:ℝ) / √(N:ℝ) :=
    (one_le_div (by positivity)).mpr (sqrt_le_sqrt (Nat.cast_le.mpr hm))
  have h := log_le_sub_one_of_pos (zero_lt_one.trans_le ha)
  rw [log_div (by positivity) (by positivity),log_sqrt hm0.le,log_sqrt hn0.le] at h
  have he : log M ≤ √(M:ℝ)/√(N:ℝ) * log N := by nlinarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
  rw [H,H,div_le_div_iff₀ (by linarith) (by linarith)]
  rwa [mul_comm (√(N:ℝ))]

/-- The lower endpoint V ≥ 1 is required for the weights to sum to one. -/
theorem one_le_V {N : ℕ} (hn : 2 ≤ N) : 1 ≤ V N := by
  have hn1 : 1 < (N:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn1
  apply one_le_rpow _ (by norm_num)
  rw [H,one_le_div (log_pos hn1)]
  have h := log_le_sub_one_of_pos (by positivity : 0 < √(N:ℝ) / 2)
  rw [log_div (by positivity) (by norm_num),log_sqrt hn0.le] at h
  linarith [log_two.2]

/-- The rounded figure 1.63·10¹⁴ in Section 3 has this exact integer
threshold. The weights can first change the sum at 2/5 at this N. -/
theorem five_le_V_iff (N : ℕ) : 5 ≤ V N ↔ 163434590798497 ≤ N := by
  have hH : 0 ≤ H N := by
    by_cases h : N = 0
    · simp [h,H]
    have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact div_nonneg (sqrt_nonneg _) (log_nonneg h1)
  rw [V,one_div,le_rpow_inv_iff_of_pos (by norm_num) hH (by norm_num),
    show (8:ℝ) = ↑(8:ℕ) by norm_num,rpow_natCast]
  refine ⟨fun hv => ?_,fun hn => above.trans (mono (by decide) hn)⟩
  by_contra! hlt
  by_cases h8 : 8 ≤ N
  · exact ((mono h8 (show N ≤ 163434590798496 by omega)).trans_lt below).not_ge hv
  by_cases h2 : 2 ≤ N
  · have hn : 2 ≤ (N:ℝ) := by exact_mod_cast h2
    have hs : √(N:ℝ) ≤ 3 := (sqrt_le_iff.mpr ⟨by norm_num, by
      exact_mod_cast (show N ≤ 3^2 by omega)⟩)
    have hl := log_two.1.trans_le (log_le_log (by norm_num) hn)
    rw [H,le_div_iff₀ (by linarith)] at hv
    linarith
  interval_cases N <;> norm_num [H] at hv

end Intersective.SquareDilation
