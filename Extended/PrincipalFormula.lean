module

public import PaperLib.NumberTheory.LFunctions.PsiExplicitFormula
import all PaperLib.NumberTheory.LFunctions.PsiExplicitFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Truncating the zeta explicit formula at a common height above all endpoints

Adapted from google-deepmind/formal-papers, Apache-2.0,
PaperLib/NumberTheory/LFunctions/PsiExplicitFormula.lean, Sections 3–4.
The contour identity itself is imported from that module. Here T ≥ x,
so the logarithm on the three new edges is bounded in terms of T, and
the total error is O((log T)^2) uniformly for 2 ≤ x ≤ T.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace RiemannZeta

/-- Horizontal edge bound on `[-1/2, c] + y * I` for `2 ≤ x, T` and `|y| ≥ T`. -/
private lemma norm_horizontal_high_le {x T y C_hor : ℝ}
    (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hyT : T ≤ |y|) (hC_hor : 0 < C_hor)
    (hlog_bd : ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_hor * (Real.log T) ^ 2) :
    let c : ℝ := 1 + 1 / Real.log x
    ‖∫ σ in (-1 / 2 : ℝ)..c,
        -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log T) ^ 2 / T) := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_le : c ≤ 1 + 1 / Real.log 2 := by dsimp only [c]; gcongr
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hc_le3 : c ≤ 3 := by
    have hinv : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2]; linarith
    linarith
  have hxc : x ^ c = x * Real.exp 1 := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hbd_pt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c,
      ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
        (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        C_hor * Real.exp 1 * (x * (Real.log T) ^ 2 / T) := by
    intro σ hσ
    rw [Set.uIoc_of_le (by linarith)] at hσ
    have hlog := hlog_bd σ hσ.1.le (hσ.2.trans hc_le3)
    have hpow_bd : ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ x * Real.exp 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      rw [← hxc]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2
    have hden_ge : T ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ := by
      have him : ((σ : ℂ) + (y : ℂ) * I).im = y := by simp
      calc T ≤ |y| := hyT
        _ = |((σ : ℂ) + (y : ℂ) * I).im| := by rw [him]
        _ ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ := Complex.abs_im_le_norm _
    rw [norm_div, norm_mul, norm_neg]
    have h1 := div_le_div₀ (by positivity)
      (mul_le_mul hlog hpow_bd (norm_nonneg _) (by positivity)) (by linarith) hden_ge
    calc ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ *
          ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ / ‖(σ : ℂ) + (y : ℂ) * I‖
        ≤ (C_hor * (Real.log T) ^ 2) * (x * Real.exp 1) / T := h1
      _ = C_hor * Real.exp 1 * (x * (Real.log T) ^ 2 / T) := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
  have hlen : |c - (-1 / 2 : ℝ)| ≤ 2 + 1 / Real.log 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  calc ‖∫ σ in (-1 / 2 : ℝ)..c,
        -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖
      ≤ C_hor * Real.exp 1 * (x * (Real.log T) ^ 2 / T) * |c - (-1 / 2 : ℝ)| := hnorm
    _ ≤ C_hor * Real.exp 1 * (x * (Real.log T) ^ 2 / T) * (2 + 1 / Real.log 2) := by gcongr
    _ = C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log T) ^ 2 / T) := by ring


/-- Left vertical edge bound on `-1/2 + [-T', T'] * I` for all `2 ≤ x, T` and
`T ≤ T' ≤ T + 1`. -/
private lemma norm_left_high_le {x T T' C_left : ℝ}
    (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hT'lo : T ≤ T') (hT'hi : T' ≤ T + 1)
    (hC_left : 0 < C_left)
    (hleft : ∀ y : ℝ,
      ‖logDeriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ C_left * Real.log (|y| + 2)) :
    ‖∫ y in (-T')..T',
        -logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      48 * C_left * ((Real.log T) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hT'_pos : 0 < T' := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hle_int : ‖∫ y in (-T')..T',
        -logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y in (-T')..T', (6 * C_left * Real.log T * x ^ (-1 / 2 : ℝ)) * (2 / (1 + |y|)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
    · filter_upwards with y hy
      have hy_abs : |y| ≤ T' := abs_le.mpr ⟨hy.1.le, hy.2⟩
      have hlog_y : Real.log (|y| + 2) ≤ 3 * Real.log T := by
        have hsq : 4 ≤ T ^ 2 := by nlinarith
        have h1 : |y| + 2 ≤ T ^ 3 := by nlinarith
        calc Real.log (|y| + 2) ≤ Real.log (T ^ 3) := Real.log_le_log (by positivity) h1
          _ = 3 * Real.log T := by rw [Real.log_pow]; ring
      have hld : ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          3 * C_left * Real.log T := by
        have hcast : ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by push_cast; ring
        rw [hcast]
        calc ‖logDeriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖
            ≤ C_left * Real.log (|y| + 2) := hleft y
          _ ≤ C_left * (3 * Real.log T) := by gcongr
          _ = 3 * C_left * Real.log T := by ring
      have hpow : ‖(x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ = x ^ (-1 / 2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
      have hden : (1 + |y|) / 4 ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
        have h1 : (1 / 2 : ℝ) ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
          have h := Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
          have hre : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).re = -1 / 2 := by simp
          rw [hre, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num] at h
          exact h
        have h2 : |y| ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
          have h := Complex.abs_im_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
          simpa using h
        linarith
      rw [norm_div, norm_mul, norm_neg, hpow]
      calc ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ *
            x ^ (-1 / 2 : ℝ) / ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖
          ≤ (3 * C_left * Real.log T) * x ^ (-1 / 2 : ℝ) / ((1 + |y|) / 4) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
        _ = (6 * C_left * Real.log T * x ^ (-1 / 2 : ℝ)) * (2 / (1 + |y|)) := by
            field_simp; ring
    · exact (continuous_const.mul (continuous_const.div
        (continuous_const.add continuous_abs)
        (fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne'))).intervalIntegrable _ _
  have hint_abs : ∫ y in (-T')..T', (2 : ℝ) / (1 + |y|) = 4 * Real.log (1 + T') := by
    have hcont_f : Continuous fun y : ℝ ↦ (2 : ℝ) / (1 + |y|) :=
      continuous_const.div (continuous_const.add continuous_abs)
        (fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne')
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (-T') 0) (hcont_f.intervalIntegrable 0 T')]
    have hpos_int : ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) = 2 * Real.log (1 + T') := by
      have hcongr : ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) =
          ∫ y in (0 : ℝ)..T', (2 : ℝ) * (1 + y)⁻¹ :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hT'_pos.le] at hy
          rw [abs_of_nonneg hy.1, div_eq_mul_inv]
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hftc : ∫ y in (0 : ℝ)..T', (1 + y)⁻¹ = Real.log (1 + T') := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y ↦ Real.log (1 + y)) (f' := fun y ↦ (1 + y)⁻¹)
          (fun y hy ↦ by
            rw [Set.uIcc_of_le hT'_pos.le] at hy
            have hd : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 y := (hasDerivAt_id y).const_add 1
            simpa using hd.log (by linarith [hy.1]))
          ((continuousOn_const.add continuousOn_id).inv₀ (fun y hy ↦ by
            rw [Set.uIcc_of_le hT'_pos.le] at hy
            change (1 : ℝ) + y ≠ 0; linarith [hy.1])).intervalIntegrable
        simpa only [add_zero, Real.log_one, sub_zero] using h
      rw [hftc]
    have hneg_int : ∫ y in (-T')..(0 : ℝ), (2 : ℝ) / (1 + |y|) =
        ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) := by
      simpa only [neg_zero, abs_neg] using
        (intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ (2 : ℝ) / (1 + |y|))
          (a := 0) (b := T')).symm
    rw [hneg_int, hpos_int]; ring
  rw [intervalIntegral.integral_const_mul, hint_abs] at hle_int
  have hlog1T : Real.log (1 + T') ≤ 2 * Real.log T := by
    have h1 : 1 + T' ≤ T ^ 2 := by nlinarith
    calc Real.log (1 + T') ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log T := by rw [Real.log_pow]; ring
  have hlog1T_nn : 0 ≤ Real.log (1 + T') := Real.log_nonneg (by linarith)
  have hxm : x ^ (-1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  calc ‖∫ y in (-T')..T',
        -logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖
      ≤ (6 * C_left * Real.log T * x ^ (-1 / 2 : ℝ)) * (4 * Real.log (1 + T')) := hle_int
    _ ≤ (6 * C_left * Real.log T * 1) * (4 * (2 * Real.log T)) := by gcongr
    _ = 48 * C_left * ((Real.log T) ^ 2) := by ring

/-- Shifting the truncated zero sum from height `T' ∈ [T, T + 1]` down to `T` incurs error
`O(x * (log T) ^ 2 / T)` for all `2 ≤ x, T`. -/
private lemma norm_zero_sum_high_le {x T T' C_cnt : ℝ}
    (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hT'hi : T' ≤ T + 1) (hC_cnt : 0 < C_cnt)
    (hcnt : ((zetaZeroCount 0 (T + 1) - zetaZeroCount 0 T : ℕ) : ℝ) ≤
      C_cnt * Real.log (T + 2)) :
    ‖∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
        (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      (2 * C_cnt / Real.log 2) * (x * (Real.log T) ^ 2 / T) := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogT_ge : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlogT_pos : 0 < Real.log T := hlog2.trans_le hlogT_ge
  have hsub_T1 : zetaZerosInBox 0 T ⊆ zetaZerosInBox 0 (T + 1) := fun ρ hρ ↦ by
    obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
    exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
  have hsub_sdiff : zetaZerosInBox 0 T' \ zetaZerosInBox 0 T ⊆
      zetaZerosInBox 0 (T + 1) \ zetaZerosInBox 0 T := fun ρ hρ ↦ by
    obtain ⟨hT', hnot⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hT'
    exact Finset.mem_sdiff.mpr ⟨mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans hT'hi⟩, hnot⟩
  have hnat_cnt : ∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T, zetaZeroOrder ρ ≤
      zetaZeroCount 0 (T + 1) - zetaZeroCount 0 T := by
    have hsplit : ∑ ρ ∈ zetaZerosInBox 0 (T + 1) \ zetaZerosInBox 0 T, zetaZeroOrder ρ +
        zetaZeroCount 0 T = zetaZeroCount 0 (T + 1) :=
      Finset.sum_sdiff hsub_T1
    have hle := Finset.sum_le_sum_of_subset (f := zetaZeroOrder) hsub_sdiff
    omega
  have hlog_T2 : Real.log (T + 2) ≤ 2 * Real.log T := by
    have h1 : T + 2 ≤ T ^ 2 := by nlinarith
    calc Real.log (T + 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log T := by rw [Real.log_pow]; ring
  have hrat : (1 : ℝ) ≤ Real.log T / Real.log 2 := (one_le_div hlog2).mpr hlogT_ge
  calc ‖∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
          (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
      ≤ ∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
          (zetaZeroOrder ρ : ℝ) * (x / T) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ by
          obtain ⟨hT', hnot⟩ := Finset.mem_sdiff.mp hρ
          obtain ⟨hζ, hlo, hhi, _⟩ := mem_zetaZerosInBox.mp hT'
          have him_gt : T < |ρ.im| := by
            by_contra hle; push Not at hle
            exact hnot (mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
          have hpow : ‖(x : ℂ) ^ ρ‖ ≤ x := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
            exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hhi).trans_eq (Real.rpow_one x)
          rw [mul_div_assoc, norm_mul, norm_div, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left
            (div_le_div₀ hx_pos.le hpow (by linarith) (him_gt.le.trans (Complex.abs_im_le_norm ρ)))
            (Nat.cast_nonneg _))
    _ = ((∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T, zetaZeroOrder ρ : ℕ) : ℝ) * (x / T) := by
          rw [← Finset.sum_mul]; push_cast; rfl
    _ ≤ ((zetaZeroCount 0 (T + 1) - zetaZeroCount 0 T : ℕ) : ℝ) * (x / T) := by gcongr
    _ ≤ (C_cnt * Real.log (T + 2)) * (x / T) := by gcongr
    _ ≤ (C_cnt * (2 * Real.log T)) * (x / T) * 1 := by rw [mul_one]; gcongr
    _ ≤ (C_cnt * (2 * Real.log T)) * (x / T) * (Real.log T / Real.log 2) := by gcongr
    _ = (2 * C_cnt / Real.log 2) * (x * (Real.log T) ^ 2 / T) := by ring

theorem exists_psiZero_explicit_formula_high :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → x ≤ T →
      ‖(psiZero x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ zetaZerosInBox 0 T,
          (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        C * (Real.log T) ^ 2 := by
  obtain ⟨C_per, hC_per, hper⟩ :=
    DirichletCharacter.exists_perron_twist_vonMangoldt_error_le_distOtherPrimePow
  obtain ⟨C_hor, hC_hor, hhor⟩ := exists_good_height_and_logDeriv_bound
  obtain ⟨C_left, hC_left, hleft⟩ := exists_norm_logDeriv_riemannZeta_neg_half_le
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := exists_zetaZeroCount_unit_strip_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_res0 : ℝ := ‖logDeriv riemannZeta 0‖ / (Real.log 2) ^ 2
  set C_h : ℝ := (2 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2)) / (2 * π)
  set C_l : ℝ := (48 * C_left) / (2 * π)
  set C_sh : ℝ := 2 * C_cnt / Real.log 2
  set C_tot : ℝ := C_per * (1 / Real.log 2 + 1) + C_res0 + C_h + C_l + C_sh
  refine ⟨C_tot, by positivity, fun x T hx2 hT hxT ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  have hT_pos : 0 < T := by linarith
  have hlogT_ge : Real.log x ≤ Real.log T := Real.log_le_log hx_pos hxT
  have hlogT_pos : 0 < Real.log T := hlogx_pos.trans_le hlogT_ge
  have hfactor : x * (Real.log T) ^ 2 / T ≤ (Real.log T) ^ 2 := by
    rw [div_le_iff₀ hT_pos, mul_comm x]
    exact mul_le_mul_of_nonneg_left hxT (sq_nonneg _)
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  obtain ⟨T', hT'lo, hT'hi, hno_zero, hhor_bd⟩ := hhor T hT
  have hT'_pos : 0 < T' := by linarith
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  set I_top : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)
  set I_bot : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)
  set I_left : ℂ := ∫ y in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
  set I_per : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ t in (-T')..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
      TauCeti.perronIntegrand x c t
  have hper_T : ‖I_per - (psiZero x : ℂ)‖ ≤
      C_per * (Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) +
        x * (Real.log x) ^ 2 / T) := by
    have h1 := hper (1 : DirichletCharacter ℂ 1) x T' hx2 (by linarith)
    rw [DirichletCharacter.LFunction_modOne_eq, ← ofReal_psiZero] at h1
    have hdist_pos : 0 < Real.distOtherPrimePow x := Real.distOtherPrimePow_pos x
    have hmin_le : min 1 (x / (T' * Real.distOtherPrimePow x)) ≤
        min 1 (x / (T * Real.distOtherPrimePow x)) :=
      min_le_min_left 1 (div_le_div_of_nonneg_left hx_pos.le (by positivity) (by gcongr))
    exact h1.trans (by gcongr)
  have hper_bd : ‖I_per - (psiZero x : ℂ)‖ ≤
      C_per * (1 / Real.log 2 + 1) * (Real.log T) ^ 2 := by
    have hj : Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) ≤ Real.log T :=
      (mul_le_of_le_one_right hlogx_pos.le (min_le_left _ _)).trans hlogT_ge
    have hu : Real.log T ≤ 1 / Real.log 2 * (Real.log T) ^ 2 := by
      rw [one_div, le_inv_mul_iff₀ hlog2, sq]
      exact mul_le_mul_of_nonneg_right (hlogx_ge.trans hlogT_ge) hlogT_pos.le
    have hs : x * (Real.log x) ^ 2 / T ≤ (Real.log T) ^ 2 :=
      le_trans (by gcongr) hfactor
    rw [mul_assoc, add_mul, one_mul]
    exact hper_T.trans (mul_le_mul_of_nonneg_left (add_le_add (hj.trans hu) hs) hC_per.le)
  have hdiv_res := rect_contour_shift_explicitIntegrand hx_pos hc_gt1 hT'_pos hno_zero
  have hI_top :
      ‖I_top‖ ≤ C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * ((Real.log T) ^ 2) :=
    (norm_horizontal_high_le hx2 hT (by rwa [abs_of_pos hT'_pos]) hC_hor
      (fun σ h1 h2 ↦ (hhor_bd σ h1 h2).1)).trans (mul_le_mul_of_nonneg_left hfactor (by positivity))
  have hI_bot :
      ‖I_bot‖ ≤ C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * ((Real.log T) ^ 2) :=
    (norm_horizontal_high_le hx2 hT (by rwa [abs_neg, abs_of_pos hT'_pos]) hC_hor
      (fun σ h1 h2 ↦ by
        rw [show (σ : ℂ) + ((-T' : ℝ) : ℂ) * I = (σ : ℂ) - (T' : ℂ) * I by push_cast; ring]
        exact (hhor_bd σ h1 h2).2)).trans (mul_le_mul_of_nonneg_left hfactor (by positivity))
  have hI_left : ‖I_left‖ ≤ 48 * C_left * ((Real.log T) ^ 2) :=
    norm_left_high_le hx2 hT hT'lo hT'hi hC_left hleft
  have hsh := (norm_zero_sum_high_le hx2 hT hT'hi hC_cnt (hcnt T (by linarith))).trans
    (mul_le_mul_of_nonneg_left hfactor (by positivity))
  have hsub_T : zetaZerosInBox 0 T ⊆ zetaZerosInBox 0 T' := fun ρ hρ ↦ by
    obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
    exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans hT'lo⟩
  have hsplit_Z :
      ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
      (∑ ρ ∈ zetaZerosInBox 0 T, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) +
      (∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
        (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) :=
    (Finset.sum_sdiff hsub_T).symm.trans (add_comm _ _)
  have hdiff_id : (psiZero x : ℂ) - (x : ℂ) +
      ∑ ρ ∈ zetaZerosInBox 0 T, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
      -(I_per - (psiZero x : ℂ)) + (-logDeriv riemannZeta 0) +
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) -
      ∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
        (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
    linear_combination hdiv_res - hsplit_Z
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hres0_bd : ‖logDeriv riemannZeta 0‖ ≤ C_res0 * ((Real.log T) ^ 2) := by
    have he : (Real.log 2) ^ 2 ≤ (Real.log T) ^ 2 :=
      pow_le_pow_left₀ hlog2.le (hlogx_ge.trans hlogT_ge) _
    exact (le_of_eq (div_mul_cancel₀ ‖logDeriv riemannZeta 0‖
      (by positivity : (Real.log 2) ^ 2 ≠ 0)).symm).trans
        (mul_le_mul_of_nonneg_left he (by positivity))
  have hedges : (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖ ≤
      (C_h + C_l) * ((Real.log T) ^ 2) := by
    have h1 : ‖I_top - I_bot + I * I_left‖ ≤ ‖I_top‖ + ‖I_bot‖ + ‖I_left‖ :=
      (norm_add_le _ _).trans <| by
        rw [norm_mul, Complex.norm_I, one_mul]; gcongr; exact norm_sub_le I_top I_bot
    calc (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖
        ≤ (2 * π)⁻¹ * ((2 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2) + 48 * C_left) *
            ((Real.log T) ^ 2)) := by gcongr; linarith
      _ = (C_h + C_l) * ((Real.log T) ^ 2) := by dsimp only [C_h, C_l]; ring
  rw [hdiff_id]
  have htri : ‖-(I_per - (psiZero x : ℂ)) + (-logDeriv riemannZeta 0) +
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) -
      ∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
        (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
      ‖I_per - (psiZero x : ℂ)‖ + ‖logDeriv riemannZeta 0‖ +
      (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖ +
      ‖∑ ρ ∈ zetaZerosInBox 0 T' \ zetaZerosInBox 0 T,
        (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ := by
    refine (norm_sub_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hnorm_2piI]
    gcongr
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg, norm_neg])
  exact htri.trans (by
    dsimp only [C_tot]
    linarith only [hper_bd, hres0_bd, hedges, hsh])

/-- Uniform truncation at height T for the full Chebyshev function. -/
theorem exists_psi_explicit_formula_high :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → x ≤ T →
      ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ zetaZerosInBox 0 T,
          (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤ C * (Real.log T) ^ 2 := by
  obtain ⟨C,hC,h⟩ := exists_psiZero_explicit_formula_high
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C + 1 / Real.log 2, by positivity, ?_⟩
  intro x T hx hT hxT
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hj : ‖(Chebyshev.psi x : ℂ) - (psiZero x : ℂ)‖ ≤ 1 / Real.log 2 * (Real.log T) ^ 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine ((abs_psi_sub_psiZero_le_log hx).trans
      (Real.log_le_log (by linarith) hxT)).trans ?_
    rw [one_div, le_inv_mul_iff₀ hlog2, sq]
    exact mul_le_mul_of_nonneg_right hlogT (hlog2.le.trans hlogT)
  rw [add_mul, add_comm (C * _)]
  refine le_trans ?_ (add_le_add hj (h x T hx hT hxT))
  refine le_trans ?_ (norm_add_le _ _)
  apply le_of_eq
  congr 1
  abel

end RiemannZeta
