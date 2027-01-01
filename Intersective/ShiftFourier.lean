import Intersective.SharpCoefficient
import Intersective.ShiftKernel

/-! # Sampling the positive frequencies of a witness

The reproducing kernel identity in §10.2 and a separated-point estimate
can be used in a single integral. Apply the kernel bound before integrating
against the nonnegative witness. This gives the required sampling estimate
without a separate appeal to the general L¹ large sieve.
-/
noncomputable section
open Finset MeasureTheory AddCircle

namespace Intersective.WitnessFourier

variable {F : Set ℤ} {N : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}

def kernel (N : ℕ) (θ : ℝ) (x : UnitAddCircle) : ℂ :=
  ∑ n ∈ Icc 1 N, AddCircle.fourier (-(n:ℤ)) x * wave n θ

theorem kernel_coe (N : ℕ) (θ t : ℝ) :
    kernel N θ (t : UnitAddCircle) = shiftKernel N (θ - t) := by
  refine sum_congr rfl fun n _ => ?_
  rw [AddCircle.fourier_coe_apply, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem int_of_cont {f : UnitAddCircle → ℂ} (hf : Continuous f) :
    Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def integrand (F : Set ℤ) (N : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) (θ : ℝ) (x : UnitAddCircle) : ℂ :=
  2 * (P F N a₀ a x:ℂ) * kernel N θ x

theorem int_integrand (F : Set ℤ) (N : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) (θ : ℝ) :
    Integrable (integrand F N a₀ a θ) haarAddCircle := by
  apply int_of_cont
  have hp := continuous_P F N a₀ a
  unfold integrand kernel
  fun_prop

/-- Extract all positive coefficients at once, inserting zeros off the support. -/
theorem convolution (F : Set ℤ) (N : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) (θ : ℝ) :
    (∫ x, integrand F N a₀ a θ x ∂haarAddCircle) =
      ∑ n ∈ freqs F N, (a n:ℂ) * wave n θ := by
  let g (n : ℕ) (x : UnitAddCircle) :=
    2 * ((P F N a₀ a x:ℂ) * AddCircle.fourier (-(n:ℤ)) x) * wave n θ
  have hi (n : ℕ) (_ : n ∈ Icc 1 N) : Integrable (g n) haarAddCircle := by
    apply int_of_cont
    have hp := continuous_P F N a₀ a
    unfold g
    fun_prop
  have he (x : UnitAddCircle) : integrand F N a₀ a θ x = ∑ n ∈ Icc 1 N, g n x := by
    simp only [integrand, kernel, mul_sum, g, mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  have aux (n : ℕ) (hn : n ∈ Icc 1 N) :
      (∫ x, g n x ∂haarAddCircle) = if n ∈ freqs F N then (a n:ℂ) * wave n θ else 0 := by
    unfold g
    rw [integral_mul_const, integral_const_mul, frequency F N a₀ a (mem_Icc.mp hn).1]
    split <;> ring
  rw [sum_congr rfl aux, ← sum_filter]
  have h : (Icc 1 N).filter (· ∈ freqs F N) = freqs F N := by
    ext n
    rw [mem_filter, and_iff_right_iff_imp]
    exact fun h => mem_Icc.mpr (mem_freqs.mp h).1
  rw [h]

/-- Sample a signed cosine witness at points separated modulo one. -/
theorem sample_le {ι : Type*} (hw : Witness F N a₀ a) (hN : 0 < N)
    (S : Finset ι) (θ : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k : ℤ, 1 / (N : ℝ) ≤ |θ i - θ j - (k : ℝ)|) :
    ∑ i ∈ S, ‖∑ n ∈ freqs F N, (a n:ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * (θ i:ℂ))‖ ≤
      2 * a₀ * (4 * N * Real.log (2 * N : ℝ)) := by
  have he (n : ℕ) (t : ℝ) : Complex.exp (2 * Real.pi * Complex.I * n * (t:ℂ)) = wave n t := by
    unfold wave
    congr 1
    push_cast
    ring
  simp_rw [he, ← convolution F N a₀ a]
  let C := 4 * N * Real.log (2 * N : ℝ)
  have hi (i : ι) (_ : i ∈ S) := (int_integrand F N a₀ a (θ i)).norm
  have hp : Integrable (P F N a₀ a) haarAddCircle :=
    (continuous_P F N a₀ a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (sum_le_sum fun i _ => norm_integral_le_integral_norm
    (integrand F N a₀ a (θ i)) (μ := haarAddCircle)).trans ?_
  rw [← integral_finsetSum _ hi]
  have hb : (∫ x, 2 * P F N a₀ a x * C ∂haarAddCircle) = 2 * a₀ * C := by
    rw [integral_mul_const, integral_const_mul, integral_P]
  refine le_trans ?_ hb.le
  apply integral_mono (integrable_finsetSum _ hi) ((hp.const_mul 2).mul_const C)
  intro x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  have hp0 := P_nonneg hw (t:UnitAddCircle)
  simp only [integrand, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hp0, kernel_coe, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (shiftKernel_sum_le hN S θ t hsep) (by positivity)

end Intersective.WitnessFourier
