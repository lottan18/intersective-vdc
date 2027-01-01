import Intersective.PrimeCRTPrimePowers
import Intersective.PrimeCRTIntegral
import Intersective.PrimeCRTSmoothBounds

/-! # Appendix B. The smoothed character bound

This proves the estimate (sp-character) from the unsmoothed
Baker–Harman estimate, with precisely H = ⌊N/(log N)²⌋ and the ranges
M ≤ N^(2/3), |η| ≤ N^(−1/2).
-/

noncomputable section
open Finset Real Filter
open scoped Classical
namespace Intersective.Shifted

variable {M N : ℕ}

private theorem damped_error_bh (χ : DirichletCharacter ℂ M) (η : ℝ)
    {C H : ℝ} (hC : 0 < C) (hH : 0 < H) (hN : 1 ≤ (N:ℝ)) (hl : 1 ≤ log N)
    (h : ∀ X : ℝ, (N:ℝ)^(2/3:ℝ) ≤ X → X ≤ N →
      ‖rawPartial χ η X - rawIntegral χ η X‖ ≤
        C * (Real.sqrt X + X * Real.sqrt |η|) * (Real.log X)^2) :
    ‖damped N H η χ - (if χ = 1 then dampedIntegral H η N else 0)‖ ≤
      (1 + N / H) * (C * (Real.sqrt N + N * Real.sqrt |η|) * (log N)^2) +
        3 * ((N:ℝ)^(2/3:ℝ))^2 * log N / H := by
  have hL := Real.one_le_rpow hN (by norm_num : (0 : ℝ) ≤ 2/3)
  have hLN : (N:ℝ)^(2/3:ℝ) ≤ N :=
    by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (2/3:ℝ) ≤ 1)
  refine damped_error_bound χ η hH hL hLN hl fun X h₁ h₂ => ?_
  exact rawError_large χ η (hL.trans h₁) h₂ hC.le (h X h₁ h₂)

/-- The two endpoint errors occur only for the principal character. -/
private theorem integral_character_error (χ : DirichletCharacter ℂ M) (η : ℝ)
    (hN : 0 < (N:ℝ)) (hH : 0 < height N) (hlog : 1 ≤ log N) :
    ‖(if χ = 1 then dampedIntegral (height N) η N else 0) -
      (if χ = 1 then integral (height N) η else 0)‖ ≤ 2 := by
  split
  · exact dampedIntegral_height_error hN hH hlog η
  · norm_num

theorem smoothedCharacter_of_bakerHarman (hBH : BakerHarman) : SmoothedCharacter := by
  obtain ⟨C,hC,hBH⟩ := hBH
  obtain ⟨K,hK,hK'⟩ := prime_power_error_sqrt
  intro ε hε
  let δ := ε/8
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : δ * 4 < ε := by unfold δ; linarith
  filter_upwards [hBH, height_upper hδ, small_powers hδ, height_tendsto.eventually_ge_atTop 1,
    height_tendsto.eventually (absorb hδε (K + 4*C + 5)),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop 1] with N hBH hNH hs hH ha hl hn M hM hMN η hη χ
  change 1 ≤ log N at hl
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hN' : 0 < (N:ℝ) := by linarith
  have hH' : 0 < height N := by linarith
  have hX := Real.one_le_rpow hH hδ.le
  rw [Real.rpow_add hH', Real.rpow_one] at hNH
  have h₁ := hK' χ hH' η N
  have h₂ := damped_error_bh χ η hC hH' hN hl (hBH M hM hMN η hη χ)
  have h₃ := integral_character_error χ η hN' hH' hl
  have herr := smoothed_error_bound η hC.le hK hH hN hX hNH (hs N hn le_rfl).2
  have hsum :
      ‖(∑ n ∈ range (N+1), term (height N) η n * χ n) -
        (if χ = 1 then integral (height N) η else 0)‖ ≤
        (K + 4*C + 5) * (height N ^ δ)^4 *
          (Real.sqrt (height N) * Real.sqrt (1 + height N * |η|)) := by
    apply le_trans _ herr
    apply le_trans _ (add_le_add (add_le_add h₁ h₂) h₃)
    have h (u v w z : ℂ) :
        ‖u - z‖ ≤ ‖u - v‖ + ‖v - w‖ + ‖w - z‖ := by
      simpa only [sub_add_sub_cancel] using
        (norm_add_le ((u-v)+(v-w)) (w-z)).trans
          (add_le_add_left (norm_add_le (u-v) (v-w)) _)
    exact h _ _ _ _
  apply hsum.trans
  have ha' : (K + 4*C + 5) * (height N ^ δ)^4 ≤ height N ^ ε := by
    rw [← Real.rpow_mul_natCast hH'.le]
    norm_num
    exact ha
  apply (mul_le_mul_of_nonneg_right ha' (by positivity :
    0 ≤ Real.sqrt (height N) * Real.sqrt (1 + height N * |η|))).trans
  rw [Real.rpow_add hH', Real.sqrt_eq_rpow (height N)]
  exact le_of_eq (by ring)

end Intersective.Shifted
