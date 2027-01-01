import Intersective.PrimeBHAbel
import Intersective.PrimeBHCount
import Intersective.PrimeBHScale

/-! # The Baker–Harman estimate from the truncated explicit formula

Abel summation introduces the oscillatory kernel for each zero and
costs at most (2 + 2πX|η|) times the uniform error of the formula.
The local counts and the critical-line condition then give the bound
uniformly throughout the range used in the shifted-primes argument.
-/

noncomputable section
open Finset Filter Real
open scoped Classical
namespace Intersective.Shifted
open BH

theorem bakerHarman_of_explicit (h : ExplicitInput) : BakerHarman := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨4 * (170*C + 6), by positivity, ?_⟩
  filter_upwards [h, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2, eventually_ge_atTop 1]
    with N h hl h₂ hn M hM hMN η hη χ X hNX hXN
  change 1 ≤ log N at hl
  change 2 ≤ (N:ℝ)^(2/3:ℝ) at h₂
  have hX := h₂.trans hNX
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := zero_lt_one.trans_le hN
  have hη' := hη.trans (Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num))
  obtain ⟨k,ρ,hρ,hcount,hform⟩ := h M hM hMN χ
  have he : ∀ x : ℝ, 2 ≤ x → x ≤ X → ‖BH.D χ ρ x‖ ≤ C * (log N)^2 :=
    fun x hx hx' => hform x hx (hx'.trans hXN)
  have h₁ := abel_raw_error χ ρ (fun i => (hρ i).1) η hX he
  have hraw := rawError_small χ η (by norm_num : (1:ℝ) ≤ 2) le_rfl (hX.trans hXN) hl
  have hzeros := zero_sum_bands ρ hρ hcount hC η hX hl
  exact h₁.trans ((add_le_add (add_le_add le_rfl hraw) hzeros).trans
    (combine_errors hC hX hl hη' hNX hN'))

end Intersective.Shifted
