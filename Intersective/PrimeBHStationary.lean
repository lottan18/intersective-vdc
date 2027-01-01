import Intersective.PrimeBHIntegrals

/-! # The stationary and nonstationary ranges for an individual zero

Use integration by parts where the imaginary part of the slope is
bounded below. When |γ| ≥ 1 we keep only the interval
||ω|t−|γ|| ≤ √|γ|/2 for the direct estimate.
-/

noncomputable section
open Real MeasureTheory
namespace Intersective.Shifted.BH

variable {ρ : ℂ} {η X a b : ℝ}

theorem zeroIntegral_trivial (hρ : ρ.re = 1/2) (η : ℝ) (hX : 2 ≤ X) :
    ‖zeroIntegral η ρ X‖ ≤ 2 * Real.sqrt X :=
  (direct_bound hρ η (by norm_num) hX).trans (sub_le_self _ (by positivity))

private theorem lower_freq (ρ : ℂ) (η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |ρ.im| - |ω η| * t ≤ |freq η ρ t| := by
  simpa only [freq, abs_mul, abs_of_nonneg ht] using abs_sub_abs_le_abs_add ρ.im (ω η * t)

private theorem upper_freq (ρ : ℂ) (η : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |ω η| * t - |ρ.im| ≤ |freq η ρ t| := by
  simpa only [freq, add_comm ρ.im, abs_mul, abs_of_nonneg ht]
    using abs_sub_abs_le_abs_add (ω η * t) ρ.im

/-- Beyond the possible stationary range the full interval admits the
first derivative bound. -/
theorem zeroIntegral_far (hρ : ρ.re = 1/2) (hX : 2 ≤ X)
    (hg : 0 < |ρ.im|) (hfar : 2 * |ω η| * X ≤ |ρ.im|) :
    ‖zeroIntegral η ρ X‖ ≤ 8 * Real.sqrt X / |ρ.im| := by
  rw [zeroIntegral, show 8 * Real.sqrt X / |ρ.im| = 4 * Real.sqrt X / (|ρ.im|/2) by ring]
  refine first_bound hρ (by norm_num) hX le_rfl (by positivity) fun t ht => ?_
  apply le_trans _ (lower_freq ρ η (by linarith [ht.1] : 0 ≤ t))
  linarith [mul_le_mul_of_nonneg_left ht.2 (abs_nonneg (ω η))]

private theorem short_interval {G U : ℝ} (hg : 1 ≤ G) (hu : 0 < U)
    (ha : 0 < a) (hab : a ≤ b) (hbX : b ≤ X)
    (h₁ : (G-Real.sqrt G/2)/U ≤ a) (h₂ : b ≤ (G+Real.sqrt G/2)/U) :
    2 * Real.sqrt b - 2 * Real.sqrt a ≤ 4 * Real.sqrt X / Real.sqrt G := by
  have hg' : 0 < G := by linarith
  have hb := ha.trans_le hab
  rw [div_le_iff₀ hu] at h₁
  rw [le_div_iff₀ hu] at h₂
  have hsg : Real.sqrt G ≤ G := (Real.sqrt_le_left hg'.le).mpr (by nlinarith)
  have hu' : G ≤ 2 * (b*U) := by nlinarith
  have hw : (b-a)*G ≤ 2 * Real.sqrt G * b := by
    have h₃ : (b-a)*U ≤ Real.sqrt G := by linarith
    calc
      _ ≤ (b-a) * (2 * (b*U)) := mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hab)
      _ = 2 * ((b-a)*U) * b := by ring
      _ ≤ _ := by gcongr
  have hdiff : (Real.sqrt b - Real.sqrt a) * Real.sqrt b ≤ b-a := by
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg a)
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hh := (mul_le_mul_of_nonneg_right hdiff hg'.le).trans hw
  rw [le_div_iff₀ (by positivity : 0 < Real.sqrt G)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbX) (by norm_num : (0:ℝ) ≤ 4))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.sqrt b * Real.sqrt G)
  calc
    _ = 2 * ((Real.sqrt b - Real.sqrt a) * Real.sqrt b * G) := by
      linear_combination (2 * (Real.sqrt b - Real.sqrt a) * Real.sqrt b) * Real.sq_sqrt hg'.le
    _ ≤ 2 * (2 * Real.sqrt G * b) := by gcongr
    _ = _ := by
      have e := Real.sq_sqrt hb.le
      linear_combination (-4 * Real.sqrt G) * e

private theorem stationary_split (hρ : ρ.re = 1/2) (hX : 2 ≤ X)
    (hg : 1 ≤ |ρ.im|) (hu : 0 < |ω η|) :
    ‖zeroIntegral η ρ X‖ ≤ 20 * Real.sqrt X / Real.sqrt |ρ.im| := by
  let G := |ρ.im|
  let U := |ω η|
  let δ := Real.sqrt G / 2
  let L := (G-δ)/U
  let R := (G+δ)/U
  let a := min X (max 2 L)
  let b := min X (max 2 R)
  have hg' : 0 < G := zero_lt_one.trans_le hg
  have hδ : 0 < δ := by unfold δ; positivity
  have hu' : 0 < U := hu
  have ha : 2 ≤ a := le_min hX (le_max_left _ _)
  have hb : b ≤ X := min_le_left _ _
  have hLR : L ≤ R := div_le_div_of_nonneg_right (by linarith) hu.le
  have hab : a ≤ b := min_le_min le_rfl (max_le_max le_rfl hLR)
  have ha' : 0 < a := by linarith
  have hb' := ha'.trans_le hab
  have hX' : 0 < X := by linarith
  have h₁ : ‖∫ t in (2:ℝ)..a, kernel η ρ t‖ ≤ 4 * Real.sqrt X / δ := by
    rcases ha.eq_or_lt with h|h
    · rw [← h, intervalIntegral.integral_same, norm_zero]
      positivity
    · have hl : a ≤ L := by
        have hh : a ≤ max 2 L := min_le_right _ _
        exact (le_max_iff.mp hh).resolve_left h.not_ge
      refine first_bound hρ (by norm_num) ha (hab.trans hb) hδ fun t ht => ?_
      have ht' := (le_div_iff₀ hu').mp (ht.2.trans hl)
      change t * |ω η| ≤ |ρ.im| - δ at ht'
      apply le_trans _ (lower_freq ρ η (by linarith [ht.1] : 0 ≤ t))
      linarith
  have h₃ : ‖∫ t in b..X, kernel η ρ t‖ ≤ 4 * Real.sqrt X / δ := by
    rcases hb.eq_or_lt with h|h
    · rw [h, intervalIntegral.integral_same, norm_zero]
      positivity
    · have hr : R ≤ b := by
        have hh : min X (max 2 R) ≤ b := le_rfl
        exact (le_max_right _ _).trans ((min_le_iff.mp hh).resolve_left h.not_ge)
      refine first_bound hρ hb' hb le_rfl hδ fun t ht => ?_
      have ht' := (div_le_iff₀ hu').mp (hr.trans ht.1)
      change |ρ.im| + δ ≤ t * |ω η| at ht'
      apply le_trans _ (upper_freq ρ η (hb'.le.trans ht.1))
      linarith
  have h₂ : ‖∫ t in a..b, kernel η ρ t‖ ≤ 4 * Real.sqrt X / Real.sqrt G := by
    rcases hab.eq_or_lt with h|h
    · rw [h, intervalIntegral.integral_same, norm_zero]
      positivity
    · have hl : L ≤ a := by
        have hh : min X (max 2 L) ≤ a := le_rfl
        exact (le_max_right _ _).trans ((min_le_iff.mp hh).resolve_left (h.trans_le hb).not_ge)
      have hr : b ≤ R := by
        have hh : b ≤ max 2 R := min_le_right _ _
        exact (le_max_iff.mp hh).resolve_left (ha.trans_lt h).not_ge
      exact (direct_bound hρ η ha' hab).trans (short_interval hg hu ha' hab hb hl hr)
  rw [zeroIntegral, ← intervalIntegral.integral_add_adjacent_intervals
    (kernel_integrable hρ η (by norm_num) (ha.trans hab)) (kernel_integrable hρ η hb' hb),
    ← intervalIntegral.integral_add_adjacent_intervals
      (kernel_integrable hρ η (by norm_num) ha) (kernel_integrable hρ η ha' hab)]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
  unfold δ G
  exact le_of_eq (by ring)

theorem zeroIntegral_middle (hρ : ρ.re = 1/2) (η : ℝ) (hX : 2 ≤ X)
    (hg : 1 ≤ |ρ.im|) :
    ‖zeroIntegral η ρ X‖ ≤ 20 * Real.sqrt X / Real.sqrt |ρ.im| := by
  rcases (abs_nonneg (ω η)).eq_or_lt with h|h
  · have hg' : 0 < |ρ.im| := by linarith
    refine (zeroIntegral_far hρ hX hg' (by rw [← h, mul_zero, zero_mul]; exact hg'.le)).trans ?_
    exact div_le_div₀ (by positivity) (by gcongr; norm_num) (by positivity) ((Real.sqrt_le_left hg'.le).mpr (by nlinarith))
  · exact stationary_split hρ hX hg h

end Intersective.Shifted.BH
