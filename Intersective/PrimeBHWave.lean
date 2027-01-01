import Intersective.PrimeBHDefs

/-! # Derivatives of the twisted zero terms

Write z(x) = ρ + iωx. On the critical line its real part is 1/2,
so it never vanishes. Differentiating e(ηx)x^ρ/z(x) extracts the
kernel e(ηx)x^ρ/x with one integrable remainder.
-/

noncomputable section
open Real MeasureTheory
namespace Intersective.Shifted.BH

variable {ρ : ℂ} {η x a b : ℝ}

theorem rho_ne_zero (hρ : ρ.re = 1/2) : ρ ≠ 0 := by
  intro h
  simp [h] at hρ

@[simp] theorem twist_norm (η x : ℝ) : ‖twist η x‖ = 1 := norm_quasiPhase _

theorem twist_deriv (η x : ℝ) :
    HasDerivAt (twist η) (twist η x * (Complex.I * ω η)) x := by
  have h := ((((hasDerivAt_id' x).const_mul η).const_mul (2 * Real.pi)).ofReal_comp.mul_const
    Complex.I).cexp
  unfold twist quasiPhase
  simpa only [ω, mul_one, mul_comm Complex.I] using h

theorem twist_cont (η : ℝ) : Continuous (twist η) :=
  continuous_iff_continuousAt.mpr fun x => (twist_deriv η x).continuousAt

theorem freq_deriv (η : ℝ) (ρ : ℂ) (x : ℝ) : HasDerivAt (freq η ρ) (ω η) x := by
  unfold freq
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (ω η)).const_add ρ.im

theorem slope_deriv (η : ℝ) (ρ : ℂ) (x : ℝ) :
    HasDerivAt (slope η ρ) (Complex.I * ω η) x := by
  unfold slope
  simpa only [Complex.ofReal_one, mul_one] using
    ((hasDerivAt_id' x).ofReal_comp.const_mul (Complex.I * ω η)).const_add ρ

theorem slope_ne_zero (hρ : ρ.re = 1/2) (η x : ℝ) : slope η ρ x ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp [slope,hρ] at he

theorem freq_le_norm_slope (η : ℝ) (ρ : ℂ) (x : ℝ) :
    |freq η ρ x| ≤ ‖slope η ρ x‖ := by
  have hi : (slope η ρ x).im = freq η ρ x := by simp [slope,freq]
  rw [← hi]
  exact Complex.abs_im_le_norm _

theorem wave_norm (hρ : ρ.re = 1/2) (η : ℝ) (hx : 0 < x) :
    ‖wave η ρ x‖ = Real.sqrt x := by
  rw [wave, norm_mul, twist_norm, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hρ,
    Real.sqrt_eq_rpow]

theorem kernel_norm (hρ : ρ.re = 1/2) (η : ℝ) (hx : 0 < x) :
    ‖kernel η ρ x‖ = (Real.sqrt x)⁻¹ := by
  rw [kernel, norm_div, wave_norm hρ η hx, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx, Real.sqrt_div_self]

theorem zeroPower_deriv (hρ : ρ.re = 1/2) (hx : 0 < x) :
    HasDerivAt (zeroPower ρ) ((x:ℂ)^ρ / x) x := by
  have hn := rho_ne_zero hρ
  have h := ((hasDerivAt_ofReal_cpow_const hx.ne' hn).sub_const ((2:ℂ)^ρ)).div_const ρ
  rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one,
    mul_div_cancel_left₀ _ hn] at h
  exact h

theorem wave_deriv (hρ : ρ.re = 1/2) (η : ℝ) (hx : 0 < x) :
    HasDerivAt (wave η ρ) (kernel η ρ x * slope η ρ x) x := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  have h := (twist_deriv η x).mul (hasDerivAt_ofReal_cpow_const hx.ne' (rho_ne_zero hρ))
  rw [Complex.cpow_sub _ _ hn, Complex.cpow_one] at h
  have he : kernel η ρ x * slope η ρ x =
      twist η x * (Complex.I * ω η) * (x:ℂ)^ρ + twist η x * (ρ * ((x:ℂ)^ρ / x)) := by
    rw [kernel, wave, slope]
    field_simp
    ring
  rw [he]
  exact h

theorem pos_of_mem (ha : 0 < a) (hab : a ≤ b) (h : x ∈ Set.uIcc a b) : 0 < x :=
  ha.trans_le ((Set.uIcc_of_le hab ▸ h : x ∈ Set.Icc a b).1)

theorem kernel_integrable (hρ : ρ.re = 1/2) (η : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (kernel η ρ) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hp := pos_of_mem ha hab hx
  exact ((wave_deriv hρ η hp).continuousAt.div Complex.continuous_ofReal.continuousAt
    (Complex.ofReal_ne_zero.mpr hp.ne')).continuousWithinAt

def remainder (η : ℝ) (ρ : ℂ) (x : ℝ) : ℂ :=
  wave η ρ x * (Complex.I * ω η) / (slope η ρ x)^2

theorem ratio_deriv (hρ : ρ.re = 1/2) (η : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => wave η ρ t / slope η ρ t)
      (kernel η ρ x - remainder η ρ x) x := by
  have hn := slope_ne_zero hρ η x
  have h := (wave_deriv hρ η hx).div (slope_deriv η ρ x) hn
  have he : kernel η ρ x - remainder η ρ x =
      (kernel η ρ x * slope η ρ x * slope η ρ x - wave η ρ x * (Complex.I * ω η)) /
        (slope η ρ x)^2 := by
    rw [remainder]
    field_simp
  rw [he]
  exact h

theorem remainder_integrable (hρ : ρ.re = 1/2) (η : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (remainder η ρ) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hp := pos_of_mem ha hab hx
  exact (((wave_deriv hρ η hp).continuousAt.mul continuousAt_const).div
    ((slope_deriv η ρ x).continuousAt.pow 2)
    (pow_ne_zero _ (slope_ne_zero hρ η x))).continuousWithinAt

theorem kernel_parts (hρ : ρ.re = 1/2) (η : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, kernel η ρ x) = wave η ρ b / slope η ρ b -
      wave η ρ a / slope η ρ a + ∫ x in a..b, remainder η ρ x := by
  have h₁ := kernel_integrable hρ η ha hab
  have h₂ := remainder_integrable hρ η ha hab
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => wave η ρ x / slope η ρ x)
    (f' := fun x => kernel η ρ x - remainder η ρ x)
    (fun _ hx => ratio_deriv hρ η (pos_of_mem ha hab hx)) (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂] at h
  exact sub_eq_iff_eq_add.mp h

end Intersective.Shifted.BH
