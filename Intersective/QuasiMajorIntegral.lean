import Intersective.QuasiMajorGamma

/-! # Appendix A. The size and argument of the major arc integral

The coefficient of t^k in the negative exponent has positive real part.
Raising it to the power -1/k gives an argument of absolute value at most
π/(2k), so the imaginary part of the integral is dominated by its real part.
-/

noncomputable section
open Polynomial MeasureTheory

namespace Intersective

namespace QuasiMajor

private theorem sin_bound {t : ℝ} (ht : |t| ≤ Real.pi/4) :
    |Real.sin t| ≤ Real.cos t := by
  have hπ := Real.pi_pos
  have hc : Real.cos (Real.pi/4) ≤ Real.cos t := by
    refine (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith : Real.pi/4 ≤ Real.pi) ht).trans_eq ?_
    rcases le_total t 0 with hn | hp
    · rw [abs_of_nonpos hn, Real.cos_neg]
    · rw [abs_of_nonneg hp]
  rw [Real.cos_pi_div_four, ← Real.sin_pi_div_four] at hc
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  apply abs_le.mpr
  constructor
  · rw [neg_le, ← Real.sin_neg]
    exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)).trans hc
  · exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hu).trans hc

private theorem sector {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : 0 < z.re) :
    |(z ^ (↑(-1 / (k:ℝ)) : ℂ)).im| ≤ (z ^ (↑(-1 / (k:ℝ)) : ℂ)).re := by
  have hz' : z ≠ 0 := by intro he; simp [he] at hz
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hz)
  have harg : |(Complex.log z * (↑(-1 / (k:ℝ)) : ℂ)).im| ≤ Real.pi/4 := by
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Complex.log_im,
      abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hp, ← mul_div_assoc, mul_one]
    exact (div_le_iff₀ hp).mpr (by nlinarith [Real.pi_pos])
  rw [Complex.cpow_def_of_ne_zero hz', Complex.exp_im, Complex.exp_re, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (sin_bound harg) (Real.exp_pos _).le

def gammaCoeff (h : ℤ[X]) (H η : ℝ) :=
  (↑(1 / H^h.natDegree) : ℂ) - ↑(2*Real.pi*η*(h.leadingCoeff:ℝ)) * Complex.I

theorem gammaCoeff_pos (h : ℤ[X]) {H : ℝ} (hH : 0 < H) (η : ℝ) :
    0 < (gammaCoeff h H η).re := by
  simp only [gammaCoeff, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
  positivity

theorem integral_eval (h : ℤ[X]) (hk : 0 < h.natDegree) {H : ℝ} (hH : 0 < H) (η : ℝ) :
    quasiIntegral h H η =
      (gammaCoeff h H η) ^ (↑(-1 / (h.natDegree:ℝ)) : ℂ) *
      ↑(Real.Gamma (1/(h.natDegree:ℝ)+1)) := by
  rw [← integral_dens hk (gammaCoeff_pos h hH η)]
  unfold quasiIntegral
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  rw [quasiKernel, quasiSmooth, quasiPhase, Complex.ofReal_exp, ← Complex.exp_add, gammaCoeff,
    div_pow]
  congr 1
  push_cast
  ring

theorem integral_sector (h : ℤ[X]) (hk : 2 ≤ h.natDegree) {H : ℝ} (hH : 0 < H) (η : ℝ) :
    |(quasiIntegral h H η).im| ≤ (quasiIntegral h H η).re := by
  have hk' : 0 < h.natDegree := by omega
  have hG := Real.Gamma_pos_of_pos (by positivity : 0 < 1/(h.natDegree:ℝ)+1)
  rw [integral_eval h hk' hH η, Complex.mul_im, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, mul_zero, zero_add, sub_zero, abs_mul, abs_of_pos hG]
  exact mul_le_mul_of_nonneg_right (sector hk (gammaCoeff_pos h hH η)) hG.le

end QuasiMajor

open QuasiMajor

theorem quasiIntegral_bound (h : ℤ[X]) (hk : 2 ≤ h.natDegree) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 0 < H → (quasiIntegral h H 0).re = c * H ∧
      ∀ η : ℝ, ‖quasiIntegral h H η‖ ≤ c * H ∧
        |(quasiIntegral h H η).im| ≤ (quasiIntegral h H η).re := by
  have hk' : 0 < h.natDegree := by omega
  refine ⟨mass h.natDegree 1, mass_pos hk' zero_lt_one, fun H hH => ⟨?_, ?_⟩⟩
  · rw [integral_at_zero h hk' hH, Complex.ofReal_re]
  · exact fun η => ⟨integral_norm h hk' hH η, integral_sector h hk hH η⟩

end Intersective
