/-
Copyright (c) 2025 Alastair Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Irving, Terry Tao, Ruben Van de Velde
-/

import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
The original squares archive carried a backport of Mathlib's Chebyshev estimates.
On Lean 4.37.0 we import these estimates and retain only the extra range-sum
and asymptotic consequences used in the arithmetic-progression argument.
-/
open Nat hiding log
open Finset Real
open ArithmeticFunction hiding log

namespace Chebyshev

theorem sum_range_norm_vonMangoldt_le (N : ℕ) :
    (∑ n ∈ range N, ‖(vonMangoldt n : ℂ)‖) ≤ (log 4 + 4) * (N : ℝ) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg] using
    sum_range_vonMangoldt_le N

open Filter Asymptotics

theorem isLittleO_sqrt_mul_log_atTop :
    (fun x : ℝ => x.sqrt * x.log) =o[atTop] (fun x => x) := by
  have hlog : Real.log =o[atTop] Real.sqrt :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr_right
      (fun x => (Real.sqrt_eq_rpow x).symm)
  apply ((isBigO_refl Real.sqrt atTop).mul_isLittleO hlog).congr' Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact Real.mul_self_sqrt hx

/-- Prime powers of exponent at least two contribute `o(x)`, proved from
the explicit `2 sqrt(x) log(x)` estimate above. -/
theorem psi_sub_theta_isLittleO : (fun x : ℝ => psi x - theta x) =o[atTop] (fun x => x) := by
  have hbig : (fun x : ℝ => psi x - theta x) =O[atTop] (fun x => Real.sqrt x * Real.log x) := by
    rw [isBigO_iff']
    refine ⟨2, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg x) (Real.log_nonneg hx))]
    simpa only [mul_assoc] using abs_psi_sub_theta_le_sqrt_mul_log hx
  exact hbig.trans_isLittleO isLittleO_sqrt_mul_log_atTop

end Chebyshev
