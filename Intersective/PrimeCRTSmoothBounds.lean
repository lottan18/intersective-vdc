import Intersective.PrimeAnalytic

/-! # Appendix B. Absorption of the errors in partial summation

We use a common upper bound X ≥ 1 for N/H and log N. The factors X⁴
are then absorbed in H^ε using H = N^(1+o(1)).
-/

noncomputable section
open Real Filter
namespace Intersective.Shifted

private theorem cutoff_sq {N : ℝ} (hN : 1 ≤ N) :
    (N^(2/3:ℝ))^2 ≤ N * Real.sqrt N := by
  have hn : 0 < N := by linarith
  calc
    _ = N^((2/3:ℝ)*2) := by rw [Real.rpow_mul hn.le, Real.rpow_two]
    _ ≤ N^(1+1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    _ = _ := by rw [Real.rpow_add hn, Real.rpow_one, Real.sqrt_eq_rpow]

private theorem sqrt_le_height {H N X : ℝ} (hH : 1 ≤ H) (hX : 1 ≤ X)
    (hN : N ≤ H * X) : Real.sqrt N ≤ X * Real.sqrt H := by
  have h₀ : 0 ≤ H := zero_le_one.trans hH
  have h₁ : 0 ≤ X := zero_le_one.trans hX
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt h₀, mul_comm]
  exact hN.trans (mul_le_mul_of_nonneg_left (by nlinarith) h₀)

/-- The large-X and small-X integrals, the prime powers and the two
boundary terms are each controlled on the same scale. -/
theorem smoothed_error_bound {C K H N X : ℝ} (η : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hH : 1 ≤ H) (hN : 1 ≤ N) (hX : 1 ≤ X) (hNH : N ≤ H * X) (hl : log N ≤ X) :
    K * Real.sqrt N +
      ((1 + N / H) * (C * (Real.sqrt N + N * Real.sqrt |η|) * (log N)^2) +
        3 * (N^(2/3:ℝ))^2 * log N / H) + 2 ≤
      (K + 4*C + 5) * X^4 * (Real.sqrt H * Real.sqrt (1 + H * |η|)) := by
  let R := Real.sqrt (1 + H * |η|)
  let Z := Real.sqrt H * R
  have h₀ : 0 < H := by linarith
  have h₁ : 0 < X := by linarith
  have hn : 0 < N := by linarith
  have hll := Real.log_nonneg hN
  have hr : 1 ≤ R := Real.one_le_sqrt.mpr (by simpa using mul_nonneg h₀.le (abs_nonneg η))
  have hz : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hH) hr
  have hZ : 0 < Z := by linarith
  have hx4 : X ≤ X^4 := by simpa using pow_le_pow_right₀ hX (by norm_num : 1 ≤ 4)
  have h3 : X^3 ≤ X^4 := pow_le_pow_right₀ hX (by norm_num)
  have he : Real.sqrt N ≤ X * Z :=
    (sqrt_le_height hH hX hNH).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) hr) h₁.le)
  have he' : N * Real.sqrt |η| ≤ X * Z := by
    have hr' : Real.sqrt H * Real.sqrt |η| ≤ R := by
      rw [← Real.sqrt_mul h₀.le]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
    calc
      _ ≤ (H * X) * Real.sqrt |η| := mul_le_mul_of_nonneg_right hNH (Real.sqrt_nonneg _)
      _ = X * (Real.sqrt H * (Real.sqrt H * Real.sqrt |η|)) := by
        rw [← mul_assoc (Real.sqrt H) (Real.sqrt H), Real.mul_self_sqrt h₀.le]
        ring
      _ ≤ X * Z := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hr' (Real.sqrt_nonneg H)) h₁.le
  have ha : 1 + N / H ≤ 2 * X := by
    have h : N / H ≤ X := (div_le_iff₀ h₀).mpr (by rwa [mul_comm])
    linarith
  have hb : Real.sqrt N + N * Real.sqrt |η| ≤ 2 * X * Z := by linarith
  have hlarge :
      (1 + N / H) * (C * (Real.sqrt N + N * Real.sqrt |η|) * (log N)^2) ≤
        (4*C) * X^4 * Z := by
    calc
      _ ≤ (2*X) * (C * (2*X*Z) * X^2) := by gcongr
      _ = _ := by ring
  have hsmall : 3 * (N^(2/3:ℝ))^2 * log N / H ≤ 3 * X^4 * Z := by
    rw [div_le_iff₀ h₀]
    calc
      _ ≤ 3 * (N * Real.sqrt N) * X := by gcongr; exact cutoff_sq hN
      _ ≤ 3 * ((H * X) * (X * Z)) * X := by gcongr
      _ = 3 * X^3 * Z * H := by ring
      _ ≤ _ := by gcongr
  have hprime : K * Real.sqrt N ≤ K * X^4 * Z := by
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_right hx4 hZ.le)) hK
  have hbd : 2 ≤ 2 * X^4 * Z := by
    have hb := one_le_mul_of_one_le_of_one_le (hX.trans hx4) hz
    linarith
  change _ ≤ (K + 4*C + 5) * X^4 * Z
  linarith

end Intersective.Shifted
