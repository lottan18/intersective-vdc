import Intersective.QuasiMajorDefs
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Appendix A. Extending the integral to the half-line

The error from extending beyond X is bounded by splitting the exponential
weight into two equal factors and integrating the second factor exactly.
-/

noncomputable section
open Polynomial MeasureTheory

namespace Intersective.QuasiMajor

def envelope (k : ℕ) (H b t : ℝ) : ℝ := Real.exp (-b * (t/H)^k)

def mass (k : ℕ) (b : ℝ) : ℝ :=
  b ^ (-1 / (k:ℝ)) * Real.Gamma (1/(k:ℝ)+1)

theorem mass_pos {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 0 < b) : 0 < mass k b :=
  mul_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos (by positivity))

theorem integral_envelope {k : ℕ} (hk : 0 < k) {H b : ℝ} (hH : 0 < H) (hb : 0 < b) :
    ∫ t in Set.Ioi (0:ℝ), envelope k H b t = H * mass k b := by
  have he := integral_comp_mul_left_Ioi
    (fun u => Real.exp (-b * u^k)) 0 (inv_pos.mpr hH)
  have hG := integral_exp_neg_mul_rpow (p := (k:ℝ)) (by positivity) hb
  simp only [Real.rpow_natCast] at hG
  simpa only [envelope, mass, inv_inv, mul_zero, smul_eq_mul, hG, div_eq_inv_mul] using he

theorem integrable_envelope {k : ℕ} (hk : 0 < k) {H b : ℝ} (hH : 0 < H) (hb : 0 < b) :
    IntegrableOn (envelope k H b) (Set.Ioi 0) volume := by
  by_contra h
  have he := integral_envelope hk hH hb
  rw [integral_undef h] at he
  exact (mul_pos hH (mass_pos hk hb)).ne he

theorem smooth_eq_envelope (k : ℕ) (H : ℝ) : quasiSmooth k H = envelope k H 1 := by
  ext t
  simp [quasiSmooth, envelope]

theorem integrable_kernel (h : ℤ[X]) (hk : 0 < h.natDegree) {H : ℝ} (hH : 0 < H) (η : ℝ) :
    IntegrableOn (quasiKernel h H η) (Set.Ioi 0) volume := by
  apply Integrable.mono' (integrable_envelope hk hH zero_lt_one)
    (continuous_quasiKernel h H η).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by rw [norm_quasiKernel, smooth_eq_envelope]

theorem integral_at_zero (h : ℤ[X]) (hk : 0 < h.natDegree) {H : ℝ} (hH : 0 < H) :
    quasiIntegral h H 0 = (↑(mass h.natDegree 1 * H) : ℂ) := by
  simp only [quasiIntegral, quasiKernel, zero_mul, quasiPhase_zero, mul_one, smooth_eq_envelope,
    integral_complex_ofReal, integral_envelope hk hH zero_lt_one, mul_comm H]

theorem integral_norm (h : ℤ[X]) (hk : 0 < h.natDegree) {H : ℝ} (hH : 0 < H) (η : ℝ) :
    ‖quasiIntegral h H η‖ ≤ mass h.natDegree 1 * H := by
  unfold quasiIntegral
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_quasiKernel, smooth_eq_envelope, integral_envelope hk hH zero_lt_one, mul_comm H]
  exact le_rfl

theorem tail (h : ℤ[X]) (hk : 0 < h.natDegree) {H X : ℝ} (hH : 0 < H) (hX : 0 ≤ X)
    (η : ℝ) :
    ‖(∫ t in (0:ℝ)..X, quasiKernel h H η t) - quasiIntegral h H η‖ ≤
      mass h.natDegree (1/2) * (H * Real.exp (-((X/H)^h.natDegree)/2)) := by
  have hI := integrable_kernel h hk hH η
  rw [norm_sub_rev, quasiIntegral, intervalIntegral.integral_of_le hX,
    ← Set.Ioc_union_Ioi_eq_Ioi hX, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hI.mono_set Set.Ioc_subset_Ioi_self) (hI.mono_set (Set.Ioi_subset_Ioi hX)),
    add_sub_cancel_left]
  let c := Real.exp (-((X/H)^h.natDegree)/2)
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  have hE : IntegrableOn (fun t => c * envelope h.natDegree H (1/2) t) (Set.Ioi 0) volume :=
    Integrable.const_mul (integrable_envelope hk hH hhalf) c
  calc
    _ ≤ ∫ t in Set.Ioi X, c * envelope h.natDegree H (1/2) t := by
      apply norm_integral_le_of_norm_le (hE.mono_set (Set.Ioi_subset_Ioi hX))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_quasiKernel, quasiSmooth, envelope, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        have ht' : X ≤ t := (Set.mem_Ioi.mp ht).le
        have hd := pow_le_pow_left₀ (div_nonneg hX hH.le)
          (div_le_div_of_nonneg_right ht' hH.le) h.natDegree
        linarith)
    _ ≤ ∫ t in Set.Ioi (0:ℝ), c * envelope h.natDegree H (1/2) t := by
      refine setIntegral_mono_set hE (Filter.Eventually.of_forall fun t => ?_)
        (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hX))
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by
      rw [integral_const_mul, integral_envelope hk hH hhalf]
      unfold c
      ring

end Intersective.QuasiMajor
