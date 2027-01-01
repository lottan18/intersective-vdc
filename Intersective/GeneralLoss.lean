import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # The numerical estimate for the iteration

The scale y satisfies y √y = L log L. Thus the at most L/(c y) factors
from the iteration each cost O(√y log L) in the exponent. The remaining
factor 1/Q costs at most C y.
-/

namespace Intersective

open Filter Real

private theorem loss_scale {L : ℝ} (hL : 1 ≤ L) (hll : 1 ≤ log L) :
    let y := (L * log L) ^ ((2 : ℝ) / 3)
    1 ≤ y ∧ log y ≤ 2 * log L ∧ y * √y = L * log L := by
  have hp : 0 < L := by linarith
  have hlp : 0 < log L := by linarith
  have h : 0 < L * log L := by positivity
  dsimp only
  refine ⟨one_le_rpow (one_le_mul_of_one_le_of_one_le hL hll) (by norm_num), ?_, ?_⟩
  · rw [log_rpow h, log_mul hp.ne' hlp.ne']
    linarith [Real.log_le_self hlp.le]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h.le, ← Real.rpow_add h]
    norm_num

private theorem iteration_cost {L y C : ℝ} {Q K R : ℕ} (hy : 1 ≤ y)
    (hll : 1 ≤ log L) (hlogy : log y ≤ 2 * log L) (hC : 0 < C)
    (hQ : 1 < Q) (hK : 1 ≤ K) (hKy : (K : ℝ) ≤ y) (hQy : log Q ≤ C * y) :
    1 + 2 * √(1 + (R : ℝ) * y) * log ((K : ℝ) * log (2 * (Q : ℝ))) + log 2 ≤
      (2 + 2 * √(1 + (R : ℝ)) * (C + 5)) * (√y * log L) := by
  have hy0 : 0 < y := by linarith
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hs : 0 < log (2 * (Q : ℝ)) := log_pos (by linarith)
  have htwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hratio : (K : ℝ) * log (2 * (Q : ℝ)) ≤ (C + 1) * y ^ 2 := by
    calc
      _ ≤ y * ((C + 1) * y) := by
        refine mul_le_mul hKy ?_ hs.le hy0.le
        rw [log_mul (by norm_num) hQ0.ne']
        linarith
      _ = _ := by ring
  have hlog : log ((K : ℝ) * log (2 * (Q : ℝ))) ≤ (C + 5) * log L := by
    have h := log_le_log (by positivity) hratio
    rw [log_mul (show C + 1 ≠ 0 by positivity) (by positivity), log_pow, Nat.cast_ofNat] at h
    linarith [log_le_self (show 0 ≤ C + 1 by positivity),
      mul_le_mul_of_nonneg_left hll hC.le]
  have hr : √(1 + (R : ℝ) * y) ≤ √(1 + (R : ℝ)) * √y := by
    rw [← sqrt_mul (by positivity)]
    exact sqrt_le_sqrt (by linarith)
  have hprod : 2 * √(1 + (R : ℝ) * y) * log ((K : ℝ) * log (2 * (Q : ℝ))) ≤
      2 * (√(1 + (R : ℝ)) * √y) * ((C + 5) * log L) :=
    (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * √(1 + (R : ℝ) * y))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num))
        (mul_nonneg (by positivity) (by linarith)))
  have hbase : 1 ≤ √y * log L :=
    one_le_mul_of_one_le_of_one_le (le_sqrt_of_sq_le (by simpa)) hll
  linarith only [htwo, hprod, hbase]

theorem general_loss (R : ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      let L := Real.log N
      let y := (L * Real.log L) ^ ((2 : ℝ) / 3)
      ∀ Q K m : ℕ, 1 < Q → 1 ≤ K → (K : ℝ) ≤ y → c * y ≤ Real.log Q →
        Real.log Q ≤ C * y → (m : ℝ) * Real.log Q ≤ L →
        Real.exp (-B * y) ≤
          (Real.exp (-1 - 2 * Real.sqrt (1 + (R : ℝ) * y) *
            Real.log ((K : ℝ) * Real.log (2 * (Q : ℝ)))) / 2) ^ m / Q := by
  let D := 2 + 2 * √(1 + (R : ℝ)) * (C + 5)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D / c + C, by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1] with N hL hll
  let L := Real.log N
  let y := (L * Real.log L) ^ ((2 : ℝ) / 3)
  change 1 ≤ L at hL
  change 1 ≤ log L at hll
  obtain ⟨hy, hlogy, hscale⟩ := loss_scale hL hll
  change 1 ≤ y at hy
  change y * √y = L * log L at hscale
  have hy0 : 0 < y := by linarith
  dsimp only
  intro Q K m hQ hK hKy hlo hhi hm
  have hQ0 : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hstep := iteration_cost (R := R) hy hll hlogy hC hQ hK hKy hhi
  have hiter : (m : ℝ) * (√y * log L) ≤ y / c := by
    have hmc : (m : ℝ) * (c * y) ≤ L :=
      (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)).trans hm
    apply (le_div_iff₀ hc).mpr
    apply le_of_mul_le_mul_right _ hy0
    calc
      _ = (m : ℝ) * (c * y) * (√y * log L) := by ring
      _ ≤ L * (√y * log L) := mul_le_mul_of_nonneg_right hmc
        (mul_nonneg (sqrt_nonneg _) (by linarith))
      _ = y * y := by
        rw [show L * (√y * log L) = L * log L * √y by ring, ← hscale,
          mul_assoc, Real.mul_self_sqrt hy0.le]
  let A := 2 * √(1 + (R : ℝ) * y) * log ((K : ℝ) * log (2 * (Q : ℝ)))
  have hcost : (m : ℝ) * (1 + A + log 2) ≤ D * (y / c) := by
    calc
      _ ≤ (m : ℝ) * (D * (√y * log L)) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = D * ((m : ℝ) * (√y * log L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hiter hD.le
  change exp (-(D / c + C) * y) ≤ (exp (-1 - A) / 2) ^ m / (Q : ℝ)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), log_exp,
    log_div (by positivity) hQ0.ne', log_pow, log_div (by positivity) (by norm_num), log_exp]
  change log Q ≤ C * y at hhi
  rw [show D * (y / c) = D / c * y by ring] at hcost
  linarith only [hcost, hhi]

end Intersective
