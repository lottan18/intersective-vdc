import Intersective.PrimeMajor
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The range of the individual approximations and the sum of d⁻¹ᐟ⁴ -/

noncomputable section
open Finset Filter Real
namespace Intersective.Shifted

private theorem quarter_step {x : ℝ} (hx : 1 ≤ x) :
    (x-1)^(3/4:ℝ) + (3/4:ℝ) * x^(-(1/4:ℝ)) ≤ x^(3/4:ℝ) := by
  have hx' : 0 < x := by linarith
  have hs : -1 ≤ -(1/x) := neg_le_neg ((div_le_iff₀ hx').mpr (by linarith))
  have h := rpow_one_add_le_one_add_mul_self hs (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have he : (x-1)^(3/4:ℝ) ≤ (1 + 3/4 * -(1/x)) * x^(3/4:ℝ) := by
    refine le_trans (b := (1 + -(1/x))^(3/4:ℝ) * x^(3/4:ℝ)) ?_
      (mul_le_mul_of_nonneg_right h (by positivity))
    rw [← Real.mul_rpow (by linarith) hx'.le, show (1 + -(1/x)) * x = x-1 by field_simp; ring]
  rw [show -(1/4:ℝ) = 3/4-1 by norm_num, Real.rpow_sub_one hx'.ne']
  field_simp at he ⊢
  linarith

theorem sum_quarter (m : ℕ) :
    (∑ d ∈ Icc 1 m, (d:ℝ)^(-(1/4:ℝ))) ≤ (4/3:ℝ) * (m:ℝ)^(3/4:ℝ) := by
  induction m with
  | zero => simp [Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0)]
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h := quarter_step (show (1:ℝ) ≤ (↑(m+1 : ℕ):ℝ) by exact_mod_cast Nat.succ_pos _)
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
    rw [Nat.cast_add, Nat.cast_one]
    linarith

theorem sum_quarter_limit {H : ℝ} (hH : 0 < H) :
    (∑ d ∈ sq ⌊limit H⌋₊, (d:ℝ)^(-(1/4:ℝ))) ≤ (4/3:ℝ) * limit H ^ (3/4:ℝ) := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans
    ((sum_quarter _).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.floor_le (limit_pos hH).le) (by norm_num))
    (by norm_num)

theorem minor_range :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ sq ⌊limit (height N)⌋₊, d ≤ N ∧
      2 * √((N:ℝ)*d) ≤ (N:ℝ)^(2/3:ℝ) := by
  filter_upwards [height_le,height_tendsto.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (absorb (by norm_num : (1+1/7)*(1/2:ℝ) < 2/3) 2)] with N hn hH he d hd
  have hN := hH.trans hn
  have hN' : (0:ℝ) < N := by linarith
  have h : (d:ℝ) ≤ (N:ℝ)^(1/7:ℝ) := (sized (zero_lt_one.trans_le hH) hd).trans
    (Real.rpow_le_rpow (height_nonneg _) hn (by norm_num))
  refine ⟨Nat.cast_le.mp (h.trans (Real.rpow_le_self_of_one_le hN (by norm_num))),?_⟩
  refine le_trans ?_ he
  rw [Real.rpow_mul hN'.le, Real.rpow_add hN', Real.rpow_one, ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left h hN'.le)) (by norm_num)

end Intersective.Shifted
