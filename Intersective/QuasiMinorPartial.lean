import Intersective.QuasiMinorDefs
import Mathlib.NumberTheory.AbelSummation

/-! # Appendix A. Partial summation with the exponential weight

The weight is nonnegative and decreasing on the positive half-line.
The norm of the weighted sum is bounded by any common bound on the
norms of its partial sums without the weight.
-/

noncomputable section
open Polynomial MeasureTheory Finset

namespace Intersective.QuasiMinor

/-- Derivative of w(t) = exp (−(t/H)^k). -/
def slope (k : ℕ) (H t : ℝ) :=
  quasiSmooth k H t * (-(k * (t/H)^(k-1) * (1/H)))

theorem smooth_deriv (k : ℕ) (H t : ℝ) :
    HasDerivAt (quasiSmooth k H) (slope k H t) t :=
  (((hasDerivAt_id' t).div_const H).pow k).neg.exp

theorem slope_nonpos (k : ℕ) {H t : ℝ} (hH : 0 < H) (ht : 0 ≤ t) :
    slope k H t ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (quasiSmooth_pos k H t).le (neg_nonpos.mpr (by positivity))

theorem continuous_slope (k : ℕ) (H : ℝ) : Continuous (slope k H) := by
  unfold slope quasiSmooth
  fun_prop

theorem partial_formula (k : ℕ) (c : ℕ → ℂ) (H : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    ∑ n ∈ Icc 0 ⌊X⌋₊, (quasiSmooth k H n : ℂ) * c n =
      (quasiSmooth k H X : ℂ) * (∑ n ∈ Icc 0 ⌊X⌋₊, c n) -
      ∫ t in Set.Ioc 0 X, (slope k H t : ℂ) * ∑ n ∈ Icc 0 ⌊t⌋₊, c n := by
  let w (t : ℝ) := (quasiSmooth k H t : ℂ)
  have hd (t : ℝ) : HasDerivAt w (slope k H t : ℂ) t := (smooth_deriv k H t).ofReal_comp
  have hd' : deriv w = fun t => (slope k H t : ℂ) := funext fun t => (hd t).deriv
  have hi : IntegrableOn (deriv w) (Set.Icc 0 X) volume := by
    rw [hd']
    exact (Complex.continuous_ofReal.comp (continuous_slope k H)).integrableOn_Icc
  simpa only [hd'] using
    sum_mul_eq_sub_integral_mul c hX (fun t _ => (hd t).differentiableAt) hi

theorem partial_bound (k : ℕ) (c : ℕ → ℂ) {X H B : ℝ} (hX : 0 ≤ X) (hH : 0 < H)
    (hB : 0 ≤ B) (hS : ∀ t : ℕ, t ≤ ⌊X⌋₊ → ‖∑ n ∈ Icc 0 t, c n‖ ≤ B) :
    ‖∑ n ∈ Icc 0 ⌊X⌋₊, (quasiSmooth k H n : ℂ) * c n‖ ≤ B := by
  have hI : ∫ t in Set.Ioc 0 X, slope k H t = quasiSmooth k H X - quasiSmooth k H 0 := by
    rw [← intervalIntegral.integral_of_le hX]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => smooth_deriv k H t)
      ((continuous_slope k H).intervalIntegrable 0 X)
  rw [partial_formula k c H hX]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (quasiSmooth_pos _ _ _)]
  have hi : IntegrableOn (fun t => -slope k H t * B) (Set.Ioc 0 X) volume :=
    ((continuous_slope k H).neg.mul continuous_const).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine (add_le_add (mul_le_mul_of_nonneg_left (hS _ le_rfl) (quasiSmooth_pos _ _ _).le)
    (norm_integral_le_of_norm_le hi ?_)).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨ht₁,ht₂⟩ := Set.mem_Ioc.mp ht
    have hn := slope_nonpos k hH ht₁.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hn]
    exact mul_le_mul_of_nonneg_left (hS _ (Nat.floor_le_floor ht₂)) (neg_nonneg.mpr hn)
  · rw [integral_mul_const, integral_neg, hI]
    refine le_trans (le_of_eq (by ring : _ = quasiSmooth k H 0 * B)) ?_
    exact mul_le_of_le_one_left hB (quasiSmooth_le_one hH le_rfl)

def coeff (h : ℤ[X]) (r v n₀ : ℕ) (θ : ℝ) (n : ℕ) : ℂ :=
  if n₀ ≤ n ∧ n % v = r then
    (v:ℂ) * quasiPhase (θ * (↑(h.eval (n:ℤ)) : ℝ)) else 0

theorem sum_coeff (h : ℤ[X]) (r v n₀ : ℕ) (θ : ℝ) (t : ℕ) (w : ℕ → ℂ) :
    ∑ n ∈ Icc 0 t, w n * coeff h r v n₀ θ n =
      (v:ℂ) * ∑ n ∈ Icc n₀ t with n % v = r,
        w n * quasiPhase (θ * (↑(h.eval (n:ℤ)) : ℝ)) := by
  have he : ((Icc 0 t).filter fun n => n₀ ≤ n ∧ n % v = r) =
      ((Icc n₀ t).filter fun n => n % v = r) := by
    ext n
    simp [and_assoc, and_left_comm]
  simp only [coeff, mul_ite, mul_zero, ← sum_filter, he, Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem partial_quasiSum (h : ℤ[X]) (r v n₀ : ℕ) (θ : ℝ) {X H B : ℝ}
    (hX : 0 ≤ X) (hH : 0 < H) (hB : 0 ≤ B)
    (hS : ∀ t : ℕ, t ≤ ⌊X⌋₊ →
      ‖(v:ℂ) * ∑ n ∈ Icc n₀ t with n % v = r,
        quasiPhase (θ * (↑(h.eval (n:ℤ)) : ℝ))‖ ≤ B) :
    ‖quasiSum h r v n₀ ⌊X⌋₊ H θ‖ ≤ B := by
  unfold quasiSum
  rw [← sum_coeff h r v n₀ θ ⌊X⌋₊ (fun n => (quasiSmooth h.natDegree H n : ℂ))]
  apply partial_bound h.natDegree _ hX hH hB
  intro t ht
  have he := sum_coeff h r v n₀ θ t (fun _ => 1)
  simp only [one_mul] at he
  rw [he]
  exact hS t ht

end Intersective.QuasiMinor
