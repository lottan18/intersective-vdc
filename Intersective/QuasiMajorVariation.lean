import Intersective.QuasiMajorFiber
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Appendix A. Variation of the kernel and the replacement of the
polynomial by its leading monomial on the finite interval. -/

noncomputable section
open Polynomial MeasureTheory Finset

namespace Intersective.QuasiMajor

theorem phase_le (x y : ℝ) :
    ‖quasiPhase x - quasiPhase y‖ ≤ 2 * Real.pi * |x-y| := by
  have h : quasiPhase x - quasiPhase y = (quasiPhase (x-y) - 1) * quasiPhase y := by
    rw [sub_mul, ← quasiPhase_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_quasiPhase, mul_one, quasiPhase, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

/-- Total absolute size of the lower coefficients, with a factor 2π. -/
def lower (h : ℤ[X]) : ℝ :=
  2 * Real.pi * ∑ j ∈ range h.natDegree, |(h.coeff j : ℝ)|

theorem lower_nonneg (h : ℤ[X]) : 0 ≤ lower h := by unfold lower; positivity

def top (h : ℤ[X]) : ℝ := 2 * Real.pi * |(h.leadingCoeff : ℝ)|

theorem top_nonneg (h : ℤ[X]) : 0 ≤ top h := by unfold top; positivity

theorem phase_error (h : ℤ[X]) {X n : ℕ} (hX : 0 < X) (hn : n ≤ X) (η : ℝ) :
    ‖quasiPhase (η * ((h.eval (n:ℤ) : ℤ) : ℝ)) -
      quasiPhase (η * (h.leadingCoeff : ℝ) * (n:ℝ)^h.natDegree)‖ ≤
      lower h * |η| * (X : ℝ)^(h.natDegree-1) := by
  refine (phase_le _ _).trans ?_
  have he : ((h.eval (n:ℤ) : ℤ) : ℝ) - h.leadingCoeff * (n:ℝ)^h.natDegree =
      ∑ j ∈ range h.natDegree, (h.coeff j : ℝ) * (n:ℝ)^j := by
    rw [eval_eq_sum_range, sum_range_succ, coeff_natDegree]
    push_cast
    ring
  rw [mul_assoc η (h.leadingCoeff:ℝ), ← mul_sub, he, abs_mul]
  have hh : |∑ j ∈ range h.natDegree, (h.coeff j : ℝ) * (n:ℝ)^j| ≤
      (∑ j ∈ range h.natDegree, |(h.coeff j : ℝ)|) * (X:ℝ)^(h.natDegree-1) := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^j)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn : (n:ℝ) ≤ X) j).trans ?_
    apply pow_le_pow_right₀ (by exact_mod_cast hX : (1:ℝ) ≤ X)
    exact Nat.le_sub_one_of_lt (mem_range.mp hj)
  unfold lower
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (abs_nonneg η))
    (by positivity : 0 ≤ 2 * Real.pi)).trans_eq ?_
  ring

def control (h : ℤ[X]) (H η t : ℝ) : ℝ :=
  top h * |η| * t^h.natDegree - quasiSmooth h.natDegree H t

def abelConstant (h : ℤ[X]) (n₀ : ℕ) : ℝ := n₀ + 3 + top h + lower h

theorem abelConstant_pos (h : ℤ[X]) (n₀ : ℕ) : 0 < abelConstant h n₀ := by
  unfold abelConstant
  have := top_nonneg h
  have := lower_nonneg h
  positivity

end Intersective.QuasiMajor
