import Intersective.QuasiMajorTail
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Appendix A. The generalized Gaussian integral on the right half-plane

The real Gamma integral extends to complex coefficients of positive real
part by differentiation under the integral and the identity theorem.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace Intersective.QuasiMajor

private def dens (k : ℕ) (z : ℂ) (t : ℝ) := Complex.exp (-z * ↑(t^k))

private theorem norm_dens (k : ℕ) (z : ℂ) (t : ℝ) :
    ‖dens k z t‖ = Real.exp (-z.re * t^k) := by
  simp [dens, Complex.norm_exp, Complex.mul_re, -Complex.ofReal_pow]

private theorem diff_integral {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => ∫ t in Set.Ioi 0, dens k w t) z := by
  let d (w : ℂ) (t : ℝ) := dens k w t * (-1 * ↑(t^k))
  let s := {w : ℂ | z.re/2 < w.re}
  have hs : s ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show z.re/2 < z.re by linarith)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hb := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := (k:ℝ)) (by linarith) hk' (half_pos hz)
  simp only [Real.rpow_natCast] at hb
  have hmeas (w : ℂ) : Continuous (dens k w) := by unfold dens; fun_prop
  have hi : IntegrableOn (dens k z) (Set.Ioi 0) volume := by
    have hreal := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) hk' hz
    simp only [Real.rpow_natCast, Real.rpow_zero, one_mul] at hreal
    apply Integrable.mono' hreal (hmeas z).aestronglyMeasurable
    exact .of_forall fun t => le_of_eq (norm_dens _ _ _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := dens k) (F' := d) hs (.of_forall fun w => (hmeas w).aestronglyMeasurable)
    hi (show Continuous (d z) by unfold d dens; fun_prop).aestronglyMeasurable
    ?_ hb ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := Set.mem_Ioi.mp ht
    intro w hw
    change z.re/2 < w.re at hw
    dsimp only [d]
    rw [norm_mul, norm_dens, neg_one_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < t^k), mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) (by positivity)))
      (by positivity)
  · refine .of_forall fun t w _ => ?_
    exact ((hasDerivAt_id' w).neg.mul_const (↑(t^k) : ℂ)).cexp

private theorem eval_real {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 0 < b) :
    ∫ t in Set.Ioi 0, dens k (b:ℂ) t =
      (b:ℂ) ^ (↑(-1 / (k:ℝ)) : ℂ) * ↑(Real.Gamma (1/(k:ℝ)+1)) := by
  have he : dens k ↑b = fun t => (↑(Real.exp (-b * t^k)) : ℂ) := by
    ext t
    simp [dens, Complex.ofReal_exp]
  have hG := integral_exp_neg_mul_rpow (p := (k:ℝ)) (by positivity) hb
  simp only [Real.rpow_natCast] at hG
  rw [he, integral_complex_ofReal, hG, Complex.ofReal_mul, Complex.ofReal_cpow hb.le]

theorem integral_dens {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0:ℝ), Complex.exp (-z * ↑(t^k)) =
      z ^ (↑(-1 / (k:ℝ)) : ℂ) * ↑(Real.Gamma (1/(k:ℝ)+1)) := by
  let F (w : ℂ) := ∫ t in Set.Ioi 0, dens k w t
  let G (w : ℂ) := w ^ (↑(-1 / (k:ℝ)) : ℂ) * ↑(Real.Gamma (1/(k:ℝ)+1))
  let U := {w : ℂ | 0 < w.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF : DifferentiableOn ℂ F U :=
    fun _ hw => (diff_integral hk hw).differentiableWithinAt
  have hG : DifferentiableOn ℂ G U := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    exact ((hasDerivAt_id' w).differentiableAt.cpow_const (Complex.mem_slitPlane_iff.mpr (.inl hw))).mul_const _
  have hp : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have hfreq : ∃ᶠ w in 𝓝[≠] (1:ℂ), F w = G w := by
    have he : ∃ᶠ b in 𝓝[≠] (1:ℝ), 0 < b :=
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).frequently
    obtain ⟨xs,hx,hy⟩ := frequently_iff_seq_forall.mp he
    refine frequently_iff_seq_forall.mpr ⟨fun n => (xs n:ℂ), ?_, fun n => eval_real hk (hy n)⟩
    rw [tendsto_nhdsWithin_iff] at hx ⊢
    exact ⟨by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hx.1,
      hx.2.mono fun n hn => Complex.ofReal_ne_one.mpr hn⟩
  exact (hF.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd hopen) hp (by simp [U]) hfreq hz

end Intersective.QuasiMajor
