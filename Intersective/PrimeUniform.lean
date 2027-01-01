import Intersective.PrimeMinor

/-! # Section 10.1. Combining the major and minor arcs -/

noncomputable section
open Filter Finset Real
namespace Intersective.Shifted

/-- Only the endpoints of finite sums have been rounded down. -/
def witnessSum (N : ℕ) : ℝ → ℂ :=
  B ⌊limit (height N)⌋₊ N (height N)

private theorem major_error {H ε : ℝ} (hH : 1 ≤ H) :
    H^(1/2+ε) * limit H ^ 2 ≤ H^(6/7+ε) := by
  rw [limit_pow (zero_le_one.trans hH), ← Real.rpow_add (zero_lt_one.trans_le hH)]
  exact Real.rpow_le_rpow_of_exponent_le hH (by push_cast; linarith)

theorem at_zero (hm : MajorEstimate) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ‖witnessSum N 0 - (height N : ℂ)‖ ≤ height N^(6/7+ε) := by
  obtain ⟨_,_,h⟩ := complete he
  filter_upwards [hm ε he,height_tendsto.eventually_ge_atTop 1] with N hm' hH
  have h1 := (h _ (limit_floor hH)).1
  have hh := hm' 0 1 0 (by decide) (by simp)
    (by simpa using one_le_pow₀ (limit_one hH) (n:=2))
  simp only [Int.cast_zero,zero_div,zero_add,h1,one_mul,integral_zero] at hh
  exact hh.trans (major_error hH)

theorem at_zero_lower (hm : MajorEstimate) :
    ∀ᶠ N : ℕ in atTop, height N / 2 ≤ (witnessSum N 0).re := by
  filter_upwards [at_zero hm (by norm_num : (0:ℝ) < 1/14),
    height_tendsto.eventually (absorb (by norm_num : 6/7+1/14 < (1:ℝ)) 2)]
    with N h hh
  rw [Real.rpow_one] at hh
  have h1 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h)
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  linarith

/-- The main term contributes a nonnegative real part up to V.
Beyond V its whole norm is small. -/
theorem main_lower {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ H : ℝ, 1 ≤ H → ∀ (a : ℤ) (q : ℕ) (η : ℝ),
      0 < q → a.natAbs.Coprime q →
      -(K * H^(6/7+ε)) ≤ (C ⌊limit H⌋₊ a q * integral H η).re := by
  obtain ⟨K,hK,h⟩ := complete he
  refine ⟨K,hK,fun H hH a q η hq ha => ?_⟩
  obtain ⟨hb,hgood⟩ := (h _ (limit_floor hH)).2 a q hq ha
  have hH' := zero_lt_one.trans_le hH
  have hK' := zero_lt_one.trans_le hK
  by_cases hv : q ≤ ⌊limit H⌋₊
  · obtain ⟨hi,hr⟩ := hgood hv
    rw [Complex.mul_re,hi,zero_mul,sub_zero]
    exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg hr (integral_nonneg hH'.le η))
  have hvq : limit H < q := (Nat.floor_lt (limit_pos hH').le).mp (lt_of_not_ge hv)
  have hqV := Real.rpow_le_rpow_of_nonpos (limit_pos hH') hvq.le (by linarith : -1 + ε ≤ 0)
  apply neg_le.mp
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul]
  refine (mul_le_mul (hb.trans (mul_le_mul_of_nonneg_left hqV hK'.le))
    (integral_le hH'.le η) (norm_nonneg _) (by unfold limit; positivity)).trans ?_
  rw [mul_assoc,limit,← Real.rpow_mul hH'.le, ← Real.rpow_add_one hH'.ne']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH (by linarith)) hK'.le

theorem uniform_lower (hm : MajorEstimate) (hn : MinorEstimate) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ θ : ℝ, -(height N^(6/7+ε)) ≤ (witnessSum N θ).re := by
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hde : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨K,hK,hmain⟩ := main_lower hd hd'
  filter_upwards [hm _ hd,hn _ he,height_tendsto.eventually_ge_atTop 1,
    height_tendsto.eventually (absorb (by linarith : 6/7+δ < 6/7+ε) (K+1))]
    with N h1 h2 hH ha θ
  by_cases h : Major (height N) θ
  · obtain ⟨a,q,hq,hcop,hq'⟩ := h
    have hx := (h1 a q _ hq hcop hq').trans (major_error hH)
    rw [add_sub_cancel] at hx
    have hl := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hx)
    rw [Complex.sub_re] at hl
    have hmain' := hmain _ hH a q (θ - a/(q:ℝ)) hq hcop
    unfold witnessSum
    linarith
  · exact neg_le.mp ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (h2 θ h)))

end Intersective.Shifted
