import Intersective.Sector
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! §§9 and 10. The two rays, orthogonal projection, and the integral
appearing in the statement of Herron's inequality. -/
open Real Set
noncomputable section
namespace Intersective

def sectorRays (y : ℝ) := {z : ℂ | √y * |z.im| = z.re}

theorem distance_to_rays {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) :
    Metric.infDist (r : ℂ) (sectorRays y) = r / √(1+y) := by
  let z : ℂ := ⟨r*y/(1+y), r*√y/(1+y)⟩
  have hz : z ∈ sectorRays y := by
    change √y * |r*√y/(1+y)| = r*y/(1+y)
    rw [abs_of_nonneg (by positivity), ← mul_div_assoc, mul_left_comm, mul_self_sqrt hy]
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem hz).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, div_pow, Real.sq_sqrt (by positivity)]
    unfold z
    dsimp
    field_simp
    nlinarith [show r^2 * (√y)^2 = r^2 * y by rw [Real.sq_sqrt hy]]
  · apply (Metric.le_infDist ⟨z,hz⟩).mpr
    intro w hw
    by_contra! h
    rw [dist_comm] at h
    exact (ball_in_sector hy hr (Metric.mem_ball.mpr h)).ne hw

theorem ray_integral {y s₀ s : ℝ} (hy : 0 ≤ y) (h₀ : 0 < s₀) (hle : s₀ ≤ s) :
    2 * (∫ r in s₀..s, 1 / Metric.infDist (r : ℂ) (sectorRays y)) =
      2 * √(1+y) * log (s/s₀) := by
  have he : (∫ r in s₀..s, 1 / Metric.infDist (r : ℂ) (sectorRays y)) =
      ∫ r in s₀..s, √(1+y) * (1/r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hle] at hr
    dsimp only
    rw [distance_to_rays hy (h₀.trans_le hr.1), one_div_div, one_div, div_eq_mul_inv]
  have hzero : (0 : ℝ) ∉ uIcc s₀ s := by rw [uIcc_of_le hle]; exact fun h => h₀.not_ge h.1
  rw [he, intervalIntegral.integral_const_mul, integral_one_div hzero, mul_assoc]

theorem herron_ray_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hreal : ∀ r : ℝ, F r = ((F r).re : ℂ)) {y : ℝ} (hy : 0 ≤ y)
    (hp : ∀ z : ℂ, √y * |z.im| < z.re → 0 < (F z).re)
    {s₀ s : ℝ} (h₀ : 0 < s₀) (hle : s₀ ≤ s) :
    |log ((F s).re / (F s₀).re)| ≤
      2 * (∫ r in s₀..s, 1 / Metric.infDist (r : ℂ) (sectorRays y)) := by
  rw [ray_integral hy h₀ hle]
  exact herron_segment hF hreal hy hp h₀ hle

end Intersective
