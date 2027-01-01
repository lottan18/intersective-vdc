import Intersective.PrimeParameters

/-! # The relation between N, H and V in Section 10.1 -/

noncomputable section
open Finset Filter Real
namespace Intersective.Shifted

theorem height_nonneg (N : ℕ) : 0 ≤ height N := Nat.cast_nonneg _

theorem height_le : ∀ᶠ N : ℕ in atTop, height N ≤ (N:ℝ) := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with N hn
  change 1 ≤ log N at hn
  exact (Nat.floor_le (by positivity : 0 ≤ (N:ℝ) / log N ^ 2)).trans
    (div_le_self (by positivity) (one_le_pow₀ hn))

theorem height_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1-ε) ≤ height N := by
  let δ := min ε (1/2)
  have hd : 0 < δ := lt_min he (by norm_num)
  have he' := ((isLittleO_log_rpow_rpow_atTop 2 hd).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [he', eventually_ge_atTop 2] with N hN h2
  have hn : (1:ℝ) < N := by exact_mod_cast h2
  have hn' : (0:ℝ) < N := by positivity
  have hl : 0 < log N := log_pos hn
  simp only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_two,
    abs_of_nonneg (sq_nonneg (Real.log N)), abs_of_pos (Real.rpow_pos_of_pos hn' δ)] at hN
  have h1 : (N:ℝ)^(1-ε) ≤ (N:ℝ)^(1-δ) :=
    Real.rpow_le_rpow_of_exponent_le hn.le (sub_le_sub_left (min_le_left _ _) _)
  have h2' : 1 ≤ (N:ℝ)^(1-δ) :=
    Real.one_le_rpow hn.le (sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num)))
  have h3 : 2 * (N:ℝ)^(1-δ) ≤ (N:ℝ) / log N ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 2 * (N:ℝ)^(1-δ))).trans_eq ?_
    rw [Real.rpow_sub hn',Real.rpow_one]
    field_simp
  unfold height
  linarith [Nat.lt_floor_add_one ((N:ℝ) / log N ^ 2)]

theorem height_tendsto : Tendsto height atTop atTop :=
  tendsto_atTop_mono' atTop (height_lower (by norm_num : (0:ℝ) < 1/2))
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-1/2)).comp tendsto_natCast_atTop_atTop)

theorem height_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ (height N)^(1+ε) := by
  filter_upwards [height_lower (by positivity : (0:ℝ) < ε / (1+ε))] with N h
  have he' := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1+ε)
  rw [← Real.rpow_mul (by positivity),show (1-ε/(1+ε))*(1+ε) = 1 by field_simp; ring,
    Real.rpow_one] at he'
  exact he'

theorem limit_one {H : ℝ} (hH : 1 ≤ H) : 1 ≤ limit H :=
  Real.one_le_rpow hH (by norm_num)

theorem limit_pos {H : ℝ} (hH : 0 < H) : 0 < limit H :=
  Real.rpow_pos_of_pos hH _

theorem limit_pow {H : ℝ} (hH : 0 ≤ H) (n : ℕ) : limit H ^ n = H^((n:ℝ)/7) := by
  rw [limit, ← Real.rpow_mul_natCast hH]
  ring_nf

theorem limit_seven {H : ℝ} (hH : 0 ≤ H) : limit H ^ 7 = H := by
  rw [limit_pow hH]; norm_num

theorem limit_floor {H : ℝ} (hH : 1 ≤ H) : 0 < ⌊limit H⌋₊ :=
  Nat.floor_pos.mpr (limit_one hH)

theorem absorb {α β : ℝ} (h : α < β) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x^α ≤ x^β := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop C,
    eventually_gt_atTop 0] with x hx hx'
  rw [Real.rpow_sub hx'] at hx
  exact (le_div_iff₀ (by positivity)).mp hx

end Intersective.Shifted
