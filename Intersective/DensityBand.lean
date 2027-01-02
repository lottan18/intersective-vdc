import Intersective.PrimeSelection

/-! # Appendix F. Passing from a density asymptotic to a dyadic lower bound -/

namespace Intersective

open Finset Filter Real Asymptotics
open scoped Classical

noncomputable def bandFromZero (B : ℕ → Prop) (y : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊y⌋₊).filter B

theorem density_band {B : ℕ → Prop}
    (hd : ∃ d : ℝ, 0 < d ∧ (fun y : ℝ => ((bandFromZero B y).card : ℝ)) ~[atTop]
      (fun y => d * y / Real.log y)) : DensePrimes B := by
  obtain ⟨d, hd, h⟩ := hd
  obtain ⟨f, hf, he⟩ := h.exists_eq_mul
  refine ⟨d / 8, by positivity, ?_⟩
  have hh : Tendsto (fun y : ℝ => y / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_gt_atTop (2 : ℝ), he, hh.eventually he,
    hf.eventually (eventually_ge_nhds (by norm_num : (7 / 8 : ℝ) < 1)),
    hh.eventually (hf.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 9 / 8))),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * log 2)]
    with y hy h₁ h₂ hf₁ hf₂ hlog
  have hl : 0 < log y := log_pos (by linarith)
  have hl' : 0 < log (y/2) := log_pos (by linarith)
  have hsub : bandFromZero B y ⊆ bandFromZero B (y/2) ∪ band B y := by
    intro p hp
    obtain ⟨hp, hB⟩ := mem_filter.mp hp
    obtain ⟨hpy, hprime⟩ := Nat.mem_primesLE.mp hp
    apply mem_union.mpr
    rcases le_or_gt (p : ℝ) (y/2) with h | h
    · exact Or.inl (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hprime⟩, hB⟩)
    · exact Or.inr (mem_band.mpr ⟨hprime, h, (Nat.cast_le.mpr hpy).trans
        (Nat.floor_le (by linarith)), hB⟩)
  have hcard : ((bandFromZero B y).card : ℝ) ≤
      (bandFromZero B (y/2)).card + ((band B y).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  simp only [Pi.mul_apply] at h₁ h₂
  rw [h₁, h₂] at hcard
  have hsmall : f (y/2) * (d * (y/2) / log (y/2)) ≤ (3/4) * (d * y / log y) := by
    apply le_trans (mul_le_mul_of_nonneg_right hf₂ (by positivity : 0 ≤ d * (y/2) / log (y/2)))
    rw [← mul_div_assoc (9/8), ← mul_div_assoc (3/4), div_le_div_iff₀ hl' hl]
    rw [log_div (by linarith) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ d * y)]
  have hbig := mul_le_mul_of_nonneg_right hf₁ (by positivity : 0 ≤ d * y / log y)
  rw [show d / 8 * y / log y = 1 / 8 * (d * y / log y) by ring]
  linarith only [hbig, hsmall, hcard]

end Intersective
