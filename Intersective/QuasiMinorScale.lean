import Intersective.QuasiMinorDefs

/-! # Appendix A. A uniform bound for all initial segments of a progression

Put z = Mv/(2X) ≤ 1 and K = k(k−1). Multiplication of the Weyl
bracket by z^K makes all three terms increasing in the length M.
This gives the uniform estimate used in partial summation.
-/

noncomputable section

namespace Intersective.QuasiMinor

private theorem bracket {k K : ℕ} (hk : 2 ≤ k) (hK : k ≤ K)
    {X Y v M R : ℝ} (hX : 0 < X) (hY : 0 < Y) (hYX : Y ≤ X) (hv : 1 ≤ v)
    (hM : 0 < M) (hMX : M*v ≤ 2*X) (hR : 0 < R) (hRX : R ≤ X^k/Y)
    (hYR : Y < R*v^k) :
    (M*v/(2*X))^K * (1/R + 1/M + R/M^k) ≤ 3 * (v^k/Y) := by
  let z := M*v/(2*X)
  have hv' : 0 < v := zero_lt_one.trans_le hv
  have hz : 0 < z := by unfold z; positivity
  have hz1 : z ≤ 1 := (div_le_one (by positivity : 0 < 2*X)).mpr hMX
  have hz' : z ≤ M*v/X := div_le_div_of_nonneg_left (by positivity) hX (by linarith)
  have h₁ : z^K * (1/R) ≤ v^k/Y := by
    refine (mul_le_of_le_one_left (by positivity : 0 ≤ 1/R)
      (pow_le_one₀ hz.le hz1)).trans ?_
    rw [div_le_div_iff₀ hR hY, one_mul, mul_comm]
    exact hYR.le
  have h₂ : z^K * (1/M) ≤ v^k/Y := by
    refine (mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one hz.le hz1 (by omega : K ≠ 0)).trans hz') (by positivity : 0 ≤ 1/M)).trans ?_
    rw [show M*v/X * (1/M) = v/X by field_simp]
    exact div_le_div₀ (by positivity) (le_self_pow₀ hv (by omega : k ≠ 0)) hY hYX
  have h₃ : z^K * (R/M^k) ≤ v^k/Y := by
    have hp := (pow_le_pow_of_le_one hz.le hz1 hK).trans (pow_le_pow_left₀ hz.le hz' k)
    refine (mul_le_mul hp (div_le_div_of_nonneg_right hRX
      (by positivity : 0 ≤ M^k)) (by positivity) (by positivity)).trans_eq ?_
    rw [div_pow, mul_pow]
    field_simp
  change z^K * _ ≤ _
  rw [mul_add, mul_add]
  linarith

private theorem bracket_root {k : ℕ} (hk : 2 ≤ k)
    {X Y v M R : ℝ} (hX : 0 < X) (hY : 0 < Y) (hYX : Y ≤ X) (hv : 1 ≤ v)
    (hM : 0 < M) (hMX : M*v ≤ 2*X) (hR : 0 < R) (hRX : R ≤ X^k/Y)
    (hYR : Y < R*v^k) :
    M*v/(2*X) * (1/R + 1/M + R/M^k)^(1/((k:ℝ)*(k-1))) ≤
      (3:ℝ)^(1/((k:ℝ)*(k-1))) * Y^(-(1/((k:ℝ)*(k-1)))) * v^(1/((k:ℝ)-1)) := by
  let K := k*(k-1)
  have hK : k ≤ K := Nat.le_mul_of_pos_right _ (by omega)
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkr' : 0 < (k:ℝ) := by linarith
  have hkr1 : 0 < (k:ℝ)-1 := by linarith
  have hv' : 0 < v := zero_lt_one.trans_le hv
  have e₁ : (K:ℝ) * (1/((k:ℝ)*(k-1))) = 1 := by
    unfold K
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    field_simp
  have e₂ : (k:ℝ) * (1/((k:ℝ)*(k-1))) = 1/((k:ℝ)-1) := by field_simp
  have h := Real.rpow_le_rpow (by positivity)
    (bracket hk hK hX hY hYX hv hM hMX hR hRX hYR)
    (by positivity : 0 ≤ 1/((k:ℝ)*(k-1)))
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
    e₁, Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow (by positivity) hY.le,
    ← Real.rpow_natCast_mul hv'.le, e₂] at h
  refine h.trans_eq ?_
  rw [Real.rpow_neg hY.le]
  ring

theorem scale {k : ℕ} (hk : 2 ≤ k)
    {X Y v M R C ε : ℝ} (hX : 0 < X) (hY : 0 < Y) (hYX : Y ≤ X) (hv : 1 ≤ v)
    (hM : 0 < M) (hMX : M*v ≤ 2*X) (hR : 0 < R) (hRX : R ≤ X^k/Y)
    (hYR : Y < R*v^k) (hC : 0 < C) (he : 0 < ε) :
    v * (C * M^(1+ε) * (1/R + 1/M + R/M^k)^(1/((k:ℝ)*(k-1)))) ≤
      (2 * C * (2:ℝ)^ε * (3:ℝ)^(1/((k:ℝ)*(k-1)))) * X^(1+ε) *
      Y^(-(1/((k:ℝ)*(k-1)))) * v^(1/((k:ℝ)-1)) := by
  have hv' : 0 < v := zero_lt_one.trans_le hv
  have hM' : M ≤ 2*X := (le_mul_of_one_le_right hM.le hv).trans hMX
  have h := bracket_root hk hX hY hYX hv hM hMX hR hRX hYR
  let δ := 1/((k:ℝ)*(k-1))
  calc
    _ = (2*C*X) * (M^ε * (M*v/(2*X) * (1/R + 1/M + R/M^k)^δ)) := by
      dsimp only [δ]
      rw [Real.rpow_add hM, Real.rpow_one]
      field_simp
    _ ≤ (2*C*X) * ((2*X)^ε * ((3:ℝ)^δ * Y^(-δ) * v^(1/((k:ℝ)-1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (Real.rpow_le_rpow hM.le hM' he.le)
        h (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      dsimp only [δ]
      rw [Real.rpow_add hX, Real.rpow_one, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hX.le]
      ring

end Intersective.QuasiMinor
