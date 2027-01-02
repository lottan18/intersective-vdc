import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # The final estimate for the square lower bound

Here X = ⌊√N⌋, y = 4 log X, s = log (2X), and K is the cardinality of the
set of selected primes. We bound the ratio K s by y² and absorb the factor
1/(2e) into the final exponential.
-/

namespace Intersective

open Filter Real

theorem square_loss :
    ∀ᶠ N : ℕ in atTop,
      let X := Nat.sqrt N
      let y := 4 * Real.log (X : ℝ)
      let s := Real.log (2 * (X : ℝ))
      0 ≤ y ∧ 1 ≤ s ∧ ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ y →
        Real.exp (-100 * Real.sqrt (Real.log N) * Real.log (Real.log N)) ≤
          Real.exp (-1 - 2 * Real.sqrt (1 + y) * Real.log ((K : ℝ) * s)) / 2 := by
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n * n)] with N hN
    exact Nat.le_sqrt.mpr hN
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsqrt.eventually_gt_atTop 0, (hlog.comp hsqrt).eventually_ge_atTop 1,
    hlog.eventually_ge_atTop 4, (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1]
    with N hXpos hX hN hNN
  let X := (Nat.sqrt N : ℝ)
  let y := 4 * log X
  let s := log (2 * X)
  change 1 ≤ log X at hX
  change 1 ≤ log (log N) at hNN
  have hx : 0 < X := by unfold X; exact_mod_cast hXpos
  have hy : 0 < y := by unfold y; linarith
  have htwo : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs : s = log 2 + log X := Real.log_mul (by norm_num) hx.ne'
  have hs₁ : 1 ≤ s := by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hsy : s ≤ y := by unfold y; linarith
  refine ⟨hy.le, hs₁, ?_⟩
  intro K hK hKy
  have hK₁ : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKs : 1 ≤ (K : ℝ) * s := one_le_mul_of_one_le_of_one_le hK₁ hs₁
  have hratio : (K : ℝ) * s ≤ y ^ 2 := by
    rw [sq]
    exact mul_le_mul hKy hsy (by linarith) hy.le
  have hlogratio : log ((K : ℝ) * s) ≤ 2 * log y := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by linarith : 0 < (K : ℝ) * s) hratio
  have hXN : X ≤ (N : ℝ) := by unfold X; exact_mod_cast Nat.sqrt_le_self N
  have hyN : y ≤ 4 * log N := by
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx hXN) (by norm_num)
  have hlogy : log y ≤ 2 * log (log N) := by
    calc
      log y ≤ log (4 * log N) := Real.log_le_log hy hyN
      _ = log 4 + log (log N) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * log (log N) := by
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) hN]
  have hr : √(1 + y) ≤ 3 * √(log N) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ log N)]
    linarith
  have hloss : √(1 + y) * log ((K : ℝ) * s) ≤
      (3 * √(log N)) * (4 * log (log N)) :=
    mul_le_mul hr (by linarith) (Real.log_nonneg hKs) (by positivity)
  have hbase : 1 ≤ √(log N) * log (log N) :=
    one_le_mul_of_one_le_of_one_le (Real.le_sqrt_of_sq_le (by linarith)) hNN
  change exp _ ≤ exp (-1 - 2 * √(1 + y) * log ((K : ℝ) * s)) / 2
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub, Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  linarith only [hloss, hbase, htwo]

end Intersective
