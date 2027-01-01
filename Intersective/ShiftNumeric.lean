import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt

/-! # Numerical conclusion of the shifted-prime lower bound -/

open Real

namespace Intersective

/-- The floor of the square root costs at most a factor of two for all N ≥ 1.
Moving the term with c to the right avoids a separate case for large c. -/
theorem shift_numeric {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c)
    (h : (Nat.sqrt N : ℝ) / 4 * |1 - c| ≤
      2 * c * (4 * N * Real.log (2 * N : ℝ)) + (Nat.sqrt N : ℝ)^2 * (2 * c)) :
    (1 : ℝ) / 128 / (Real.sqrt N * Real.log (2 * N : ℝ)) ≤ c := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 / 2 ≤ log (2 * N : ℝ) := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_two_gt_d9, log_nonneg hn]
  have hm : (1 : ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ N from hN)) : 1 ≤ Nat.sqrt N)
  have hsqrt : √(N : ℝ) ≤ 2 * (Nat.sqrt N : ℝ) := by
    have hlt : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1)^2 := by
      exact_mod_cast Nat.lt_succ_sqrt' N
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, hlt.le⟩).trans (by linarith)
  have hcoef : 8 * N * log (2 * N : ℝ) + 2 * (Nat.sqrt N : ℝ)^2 +
      (Nat.sqrt N : ℝ) / 4 ≤ 16 * N * log (2 * N : ℝ) := by
    have hs : (Nat.sqrt N : ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    have hu : (Nat.sqrt N : ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le_self N
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)]
  have hmain : √(N : ℝ) / 8 ≤ c * (16 * N * log (2 * N : ℝ)) := by
    have hle := (mul_le_mul_of_nonneg_left (le_abs_self (1 - c))
      (by positivity : 0 ≤ (Nat.sqrt N : ℝ) / 4)).trans h
    linarith [mul_le_mul_of_nonneg_left hcoef hc]
  have hl : 0 < log (2 * N : ℝ) := by linarith
  have hr : 0 < √(N : ℝ) := by positivity
  rw [div_le_iff₀ (mul_pos hr hl)]
  apply (mul_le_mul_iff_left₀ hr).mp
  rw [mul_assoc c, mul_right_comm (√(N : ℝ)), Real.mul_self_sqrt (Nat.cast_nonneg _)]
  linarith

end Intersective
