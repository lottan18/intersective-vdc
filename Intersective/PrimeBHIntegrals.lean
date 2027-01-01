import Intersective.PrimeBHWave

/-! # Two elementary bounds for an individual zero integral

On an interval with |γ+ωt| ≥ δ the primitive of
|ω|/(γ+ωt)² is bounded by 1/δ at both endpoints. This controls
the remainder after integration by parts. On the short interval near
the stationary point we integrate 1/√t directly.
-/

noncomputable section
open Real MeasureTheory
namespace Intersective.Shifted.BH

variable {ρ : ℂ} {η x a b X δ : ℝ}

private def sg (ω : ℝ) := if 0 ≤ ω then (1 : ℝ) else -1
private def prim (η : ℝ) (ρ : ℂ) (x : ℝ) := -(sg (ω η)) * (freq η ρ x)⁻¹
private def density (η : ℝ) (ρ : ℂ) (x : ℝ) := |ω η| / (freq η ρ x)^2

private theorem prim_deriv (h : freq η ρ x ≠ 0) :
    HasDerivAt (prim η ρ) (density η ρ x) x := by
  have he : sg (ω η) * ω η = |ω η| := by
    rw [sg]
    split
    next h => rw [abs_of_nonneg h, one_mul]
    next h => rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]
  have hh := ((freq_deriv η ρ x).inv h).const_mul (-(sg (ω η)))
  rw [density, ← he, show sg (ω η) * ω η / (freq η ρ x)^2 =
    -sg (ω η) * (-ω η / (freq η ρ x)^2) by ring]
  exact hh

private theorem prim_bound (hδ : 0 < δ) (h : δ ≤ |freq η ρ x|) :
    |prim η ρ x| ≤ 1 / δ := by
  have hs : |sg (ω η)| = 1 := by unfold sg; split <;> norm_num
  rw [prim, abs_mul, abs_neg, hs, one_mul, abs_inv, one_div]
  exact inv_anti₀ hδ h

private theorem density_integrable (hab : a ≤ b) (hδ : 0 < δ)
    (h : ∀ t ∈ Set.Icc a b, δ ≤ |freq η ρ t|) :
    IntervalIntegrable (density η ρ) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro t ht
  have hn := (abs_pos.mp (hδ.trans_le (h t ht)))
  exact (continuousAt_const.div ((freq_deriv η ρ t).continuousAt.pow 2)
    (pow_ne_zero _ hn)).continuousWithinAt

private theorem density_integral_bound (hab : a ≤ b) (hδ : 0 < δ)
    (h : ∀ t ∈ Set.Icc a b, δ ≤ |freq η ρ t|) :
    (∫ t in a..b, density η ρ t) ≤ 2 / δ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := prim η ρ) (fun x hx => prim_deriv (abs_pos.mp (hδ.trans_le
      (h x (Set.uIcc_of_le hab ▸ hx))))) (density_integrable hab hδ h)]
  have h₁ := (abs_le.mp (prim_bound hδ (h a ⟨le_rfl,hab⟩))).1
  have h₂ := (abs_le.mp (prim_bound hδ (h b ⟨hab,le_rfl⟩))).2
  rw [show 2 / δ = 1 / δ + 1 / δ by ring]
  linarith

private theorem remainder_bound (hρ : ρ.re = 1/2) (hx : 0 < x) (hxX : x ≤ X)
    (hf : 0 < |freq η ρ x|) :
    ‖remainder η ρ x‖ ≤ Real.sqrt X * density η ρ x := by
  rw [remainder, norm_div, norm_mul, wave_norm hρ η hx, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, norm_pow, density, ← mul_div_assoc]
  refine div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxX) (abs_nonneg _))
    (sq_pos_of_ne_zero (abs_pos.mp hf)) ?_
  simpa only [sq_abs] using pow_le_pow_left₀ hf.le (freq_le_norm_slope η ρ x) 2

private theorem remainder_integral_bound (hρ : ρ.re = 1/2)
    (ha : 0 < a) (hab : a ≤ b) (hbX : b ≤ X) (hδ : 0 < δ)
    (h : ∀ t ∈ Set.Icc a b, δ ≤ |freq η ρ t|) :
    ‖∫ t in a..b, remainder η ρ t‖ ≤ Real.sqrt X * (2 / δ) := by
  have hi := (density_integrable hab hδ h).const_mul (Real.sqrt X)
  apply (intervalIntegral.norm_integral_le_of_norm_le hab _ hi).trans
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (density_integral_bound hab hδ h) (Real.sqrt_nonneg _)
  · exact Filter.Eventually.of_forall fun t ht =>
      remainder_bound hρ (ha.trans ht.1) (ht.2.trans hbX)
        (hδ.trans_le (h t ⟨ht.1.le,ht.2⟩))

private theorem endpoint_bound (hρ : ρ.re = 1/2) (hx : 0 < x) (hxX : x ≤ X)
    (hδ : 0 < δ) (h : δ ≤ |freq η ρ x|) :
    ‖wave η ρ x / slope η ρ x‖ ≤ Real.sqrt X / δ := by
  rw [norm_div, wave_norm hρ η hx]
  exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hxX) hδ
    (h.trans (freq_le_norm_slope _ _ _))

theorem first_bound (hρ : ρ.re = 1/2) (ha : 0 < a) (hab : a ≤ b) (hbX : b ≤ X)
    (hδ : 0 < δ) (h : ∀ t ∈ Set.Icc a b, δ ≤ |freq η ρ t|) :
    ‖∫ t in a..b, kernel η ρ t‖ ≤ 4 * Real.sqrt X / δ := by
  rw [kernel_parts hρ η ha hab]
  have h₁ := endpoint_bound hρ ha (hab.trans hbX) hδ (h a ⟨le_rfl,hab⟩)
  have h₂ := endpoint_bound hρ (ha.trans_le hab) hbX hδ (h b ⟨hab,le_rfl⟩)
  have h₃ := remainder_integral_bound hρ ha hab hbX hδ h
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add h₂ h₁)) h₃).trans
  exact le_of_eq (by ring)

theorem direct_bound (hρ : ρ.re = 1/2) (η : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ t in a..b, kernel η ρ t‖ ≤ 2 * Real.sqrt b - 2 * Real.sqrt a := by
  have hi : IntervalIntegrable (fun x => (Real.sqrt x)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (Real.continuous_sqrt.continuousAt.inv₀
      (Real.sqrt_ne_zero'.mpr (pos_of_mem ha hab hx))).continuousWithinAt
  have hder (x : ℝ) (hx : x ∈ Set.uIcc a b) :
      HasDerivAt (fun t => 2 * Real.sqrt t) (Real.sqrt x)⁻¹ x := by
    have hp := pos_of_mem ha hab hx
    have hh := (Real.hasDerivAt_sqrt hp.ne').const_mul 2
    rwa [show 2 * (1 / (2 * Real.sqrt x)) = (Real.sqrt x)⁻¹ by field_simp] at hh
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi]
  exact intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun x hx => (kernel_norm hρ η (ha.trans hx.1)).le) hi

end Intersective.Shifted.BH
