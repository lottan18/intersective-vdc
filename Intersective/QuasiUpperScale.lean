import Intersective.QuasiUpperCut

/-! # Major arc costs at the cutoffs

The bound Y V^(k+1) ≤ X^(11/12) applies even with the cost allowed
for general progressions in Section 4. Rounding X in the end of the
sum only changes the constant in the exponentially small tail.
-/
noncomputable section
open Real Polynomial
namespace Intersective

theorem quasi_major_scale {k : ℕ} (hk : 2 ≤ k) {X H : ℝ} (hX : 1 ≤ X)
    (hH : X^(1 - 1/(48*(k:ℝ)^2)) ≤ H) :
    X^(2/3:ℝ) * (quasiV k X)^(k+1) ≤ H * quasiErr k X := by
  have hk2 : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hx0 : 0 < X := by linarith
  have hfrac : 1/(2*(k:ℝ)*(2*k-1)) * ((k:ℝ)+1) ≤ 1/4 := by
    have hpos : 0 < 2*(k:ℝ)-1 := by linarith
    field_simp
    nlinarith [sq_nonneg ((k:ℝ) - 2)]
  have hfrac' : 11/12 ≤ (1 - 1/(48*(k:ℝ)^2)) + -(1/(8*(k:ℝ)^2)) := by
    field_simp
    nlinarith
  calc
    _ ≤ X^(11/12:ℝ) := by
      rw [quasiV, ← rpow_mul_natCast hx0.le, ← rpow_add hx0, Nat.cast_add, Nat.cast_one]
      exact rpow_le_rpow_of_exponent_le hX (by linarith)
    _ ≤ X^(1 - 1/(48*(k:ℝ)^2)) * quasiErr k X := by
      rw [quasiErr, ← rpow_add hx0]
      exact rpow_le_rpow_of_exponent_le hX hfrac'
    _ ≤ _ := mul_le_mul_of_nonneg_right hH (by unfold quasiErr; positivity)

namespace QuasiCut

variable {h : ℤ[X]} {N : ℕ} {b : ℝ} (D : QuasiCut h N b)
include D

theorem Xpos : 0 < quasiX h N := lt_of_lt_of_le (by norm_num) D.hX

theorem Xone : 1 ≤ quasiX h N := le_trans (by norm_num) D.hX

theorem Vone : 1 ≤ quasiV h.natDegree (quasiX h N) := by
  have hk : 2 ≤ (h.natDegree:ℝ) := by exact_mod_cast D.hk
  have hk1 : 0 < 2 * (h.natDegree:ℝ) - 1 := by linarith
  exact one_le_rpow D.Xone (by positivity)

theorem Vpos : 0 < quasiV h.natDegree (quasiX h N) := zero_lt_one.trans_le D.Vone

theorem Hpos : 0 < quasiH h.natDegree (quasiX h N) (log N) :=
  (rpow_pos_of_pos D.Xpos _).trans_le D.hHlo

theorem Xle : quasiX h N ≤ (N:ℝ) := by
  have ha : 1 ≤ (h.leadingCoeff:ℝ) := by
    exact_mod_cast (show 1 ≤ h.leadingCoeff from D.ha)
  have hx := D.Xone
  have hk := D.hk
  calc
    _ = (quasiX h N)^1 := (pow_one _).symm
    _ ≤ (quasiX h N)^h.natDegree := pow_le_pow_right₀ hx (by omega)
    _ ≤ 2 * (h.leadingCoeff:ℝ) * (quasiX h N)^h.natDegree :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    _ = _ := quasiX_power h D.hk D.ha N

theorem denominator {q : ℕ} (hq : 0 < q)
    (hqx : (q:ℝ) ≤ (h.leadingCoeff:ℝ) * quasiX h N^(2/3:ℝ)) : log q ≤ log N := by
  have hx := D.Xone
  have hk : 2 ≤ (h.natDegree:ℝ) := by exact_mod_cast D.hk
  have ha : 0 < (h.leadingCoeff:ℝ) := by exact_mod_cast D.ha
  apply log_le_log (by positivity : 0 < (q:ℝ))
  calc
    _ ≤ _ := hqx
    _ ≤ 2 * (h.leadingCoeff:ℝ) * (quasiX h N)^h.natDegree := by
      rw [← rpow_natCast]
      exact mul_le_mul (by linarith) (rpow_le_rpow_of_exponent_le hx (by linarith))
        (by positivity) (by positivity)
    _ = _ := quasiX_power h D.hk D.ha N

theorem tail :
    let X := quasiX h N
    let H := quasiH h.natDegree X (log N)
    H * exp (-(((⌊X⌋₊:ℝ)/H)^h.natDegree)/2) ≤ 1 := by
  intro X H
  let k := h.natDegree
  let L := log (N:ℝ)
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from lt_of_lt_of_le (by decide) D.hk)
  have hL : 2 * (2:ℝ)^k ≤ L := D.hL
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hX : 2 ≤ X := D.hX
  have hX0 : 0 < X := by linarith
  have hH : 0 < H := D.Hpos
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr D.hN
  have hHle : H ≤ (N:ℝ) := D.hHhi.trans ((Nat.floor_le hX0.le).trans D.Xle)
  have ht : L^(2/(k:ℝ)) / 2 ≤ (⌊X⌋₊:ℝ)/H := by
    rw [le_div_iff₀ hH]
    have hden : 0 < L^(2/(k:ℝ)) := by positivity
    change L^(2/(k:ℝ)) / 2 * (X / L^(2/(k:ℝ))) ≤ _
    rw [show L^(2/(k:ℝ)) / 2 * (X / L^(2/(k:ℝ))) = X/2 by field_simp]
    linarith [Nat.lt_floor_add_one X]
  have hu : 2*L ≤ ((⌊X⌋₊:ℝ)/H)^k := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht k)
    rw [div_pow, ← rpow_mul_natCast hL0.le, div_mul_cancel₀ _ hk.ne', rpow_two]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hL hL0.le]
  have he : exp (-(((⌊X⌋₊:ℝ)/H)^k)/2) ≤ (N:ℝ)⁻¹ := by
    rw [← exp_log hN, ← exp_neg, exp_le_exp]
    change _ ≤ -L
    linarith
  exact (mul_le_mul hHle he (exp_pos _).le hN.le).trans_eq (mul_inv_cancel₀ hN.ne')

end QuasiCut
end Intersective
