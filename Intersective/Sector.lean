import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! §§10–12. Herron's planar comparison on the positive real segment.
We prove the required case from Schwarz's lemma. The integration of the
logarithmic derivative bound is written as monotonicity of the two primitives. -/
open Real Set
noncomputable section
namespace Intersective

/-- Distance from r to either boundary ray of Re z ≥ √y |Im z|. -/
def sectorRadius (y r : ℝ) := r / √(1+y)

lemma ball_in_sector {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.ball (r : ℂ) (sectorRadius y r)) : √y * |z.im| < z.re := by
  rw [Metric.mem_ball, dist_eq_norm, sectorRadius, lt_div_iff₀ (by positivity)] at hz
  have h := pow_lt_pow_left₀ hz (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow, Complex.sq_norm, Real.sq_sqrt (by positivity), Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h
  have hcs : (r - z.re + √y * |z.im|)^2 ≤
      ((z.re-r)*(z.re-r) + z.im*z.im)*(1+y) := by
    have h1 := sq_nonneg (√y*(r-z.re) - |z.im|)
    rw [sub_sq, mul_pow, Real.sq_sqrt hy, sq_abs] at h1
    rw [add_sq, mul_pow, Real.sq_sqrt hy, sq_abs]
    nlinarith
  by_contra! hn
  nlinarith [sq_le_sq₀ hr.le (show 0 ≤ r - z.re + √y * |z.im| by linarith) |>.mpr
    (show r ≤ r - z.re + √y * |z.im| by linarith)]

/-- Local logarithmic derivative bound in a disk, the planar factor 2. -/
theorem positive_disk_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {r R : ℝ} (hR : 0 < R) (hr : F r = ((F r).re : ℂ))
    (hp : ∀ z ∈ Metric.ball (r : ℂ) R, 0 < (F z).re) :
    ‖deriv F (r : ℂ)‖ ≤ 2 * (F r).re / R := by
  set a := (F r).re
  have ha : 0 < a := hp _ (Metric.mem_ball_self hR)
  let g (z : ℂ) := (F z - a) / (F z + a)
  have hne (z : ℂ) (hz : z ∈ Metric.ball (r : ℂ) R) : F z + (a : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hh
    linarith [hp z hz]
  have hdiff : DifferentiableOn ℂ g (Metric.ball (r : ℂ) R) :=
    (hF.differentiableOn.sub_const _).div (hF.differentiableOn.add_const _) hne
  have hmap : MapsTo g (Metric.ball (r : ℂ) R) (Metric.closedBall (g r) 1) := by
    intro z hz
    have hg : g r = 0 := by unfold g; rw [hr, sub_self, zero_div]
    rw [hg, Metric.mem_closedBall, dist_zero_right]
    unfold g
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hne z hz))]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero]
    nlinarith [mul_pos ha (hp z hz)]
  have hd := Complex.norm_deriv_le_div_of_mapsTo_ball hdiff hmap hR
  have hgd := (((hF (r : ℂ)).hasDerivAt.sub_const (a : ℂ)).div
    ((hF (r : ℂ)).hasDerivAt.add_const (a : ℂ)) (hne _ (Metric.mem_ball_self hR))).deriv
  change deriv g (r : ℂ) = _ at hgd
  have hh : deriv g (r : ℂ) = deriv F (r : ℂ) / (↑a + ↑a) := by
    rw [hgd]
    simp only [hr, sub_self, zero_mul, sub_zero]
    have hnn : (a : ℂ) + a ≠ 0 := by simpa only [hr] using hne _ (Metric.mem_ball_self hR)
    field_simp
  rw [hh, norm_div, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), div_le_iff₀ (by positivity)] at hd
  exact hd.trans (le_of_eq (by ring))

/-- Herron's inequality along [s₀,s], with the exact constant of the paper. -/
theorem herron_segment {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hreal : ∀ r : ℝ, F r = ((F r).re : ℂ)) {y : ℝ} (hy : 0 ≤ y)
    (hp : ∀ z : ℂ, √y * |z.im| < z.re → 0 < (F z).re)
    {s₀ s : ℝ} (h₀ : 0 < s₀) (hle : s₀ ≤ s) :
    |log ((F s).re / (F s₀).re)| ≤ 2 * √(1+y) * log (s/s₀) := by
  let u (r : ℝ) := (F r).re
  let B := 2 * √(1+y)
  have up (r : ℝ) (hr : 0 < r) : 0 < u r := hp r (by simp [hr])
  have aux (a : ℝ) (ha : |a| = 1) :
      MonotoneOn (fun r => B * log r + a * log (u r)) (Ioi 0) := by
    have hd (r : ℝ) (hr : 0 < r) : HasDerivAt (fun x => B * log x + a * log (u x))
        (B * r⁻¹ + a * ((deriv F (r : ℂ)).re / u r)) r :=
      ((hasDerivAt_log hr.ne').const_mul B).add
        ((((hF (r : ℂ)).hasDerivAt.real_of_complex).log (up r hr).ne').const_mul a)
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt) (fun r hr =>
        (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr'
    have hr : 0 < r := interior_subset hr'
    rw [(hd r hr).deriv]
    have hbound := positive_disk_bound hF (show 0 < sectorRadius y r by unfold sectorRadius; positivity)
      (hreal r) (fun z hz => hp z (ball_in_sector hy hr hz))
    have hb : |a * ((deriv F (r : ℂ)).re / u r)| ≤ B * r⁻¹ := by
      rw [abs_mul, ha, one_mul, abs_div, abs_of_pos (up r hr), div_le_iff₀ (up r hr)]
      refine (Complex.abs_re_le_norm _).trans (hbound.trans ?_)
      unfold B sectorRadius u
      exact le_of_eq (by field_simp)
    linarith [(abs_le.mp hb).1]
  have hs := h₀.trans_le hle
  have hplus := aux 1 (by norm_num) h₀ hs hle
  have hminus := aux (-1) (by norm_num) h₀ hs hle
  change |log (u s / u s₀)| ≤ B * log (s/s₀)
  rw [log_div (up s hs).ne' (up s₀ h₀).ne', log_div hs.ne' h₀.ne', abs_le]
  constructor <;> linarith

theorem sector_comparison {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hreal : ∀ r : ℝ, F r = ((F r).re : ℂ)) {y : ℝ} (hy : 0 ≤ y)
    (hp : ∀ z : ℂ, √y * |z.im| < z.re → 0 < (F z).re)
    {s₀ s : ℝ} (h₀ : 0 < s₀) (hle : s₀ ≤ s) :
    (F s₀).re * (s₀/s) ^ (2 * √(1+y)) ≤ (F s).re := by
  have hs := h₀.trans_le hle
  have hpos := hp s (by simp [hs])
  have hpos₀ := hp s₀ (by simp [h₀])
  have h := (abs_le.mp (herron_segment hF hreal hy hp h₀ hle)).1
  rw [log_div hpos.ne' hpos₀.ne', log_div hs.ne' h₀.ne'] at h
  rw [← log_le_log_iff (by positivity) hpos, log_mul hpos₀.ne' (by positivity),
    log_rpow (by positivity), log_div h₀.ne' hs.ne']
  linarith

end Intersective
