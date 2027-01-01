import Intersective.IntegerObstruction
import Intersective.Classification

/-! # The full classification for h(ℤ)

The upper bounds pass from h(ℕ) by inclusion. The lower bounds use the
simultaneous walk and the greedy count for integer inputs.
-/
noncomputable section
open Polynomial Filter Real
namespace Intersective

/-- Theorem 1(i) for the full image. -/
theorem failure_bounds_all {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (hs : ¬SeriesSymmetry h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      exp (-C * (log N) ^ ((2:ℝ)/3)) ≤ delta (allValues h) N ∧
      delta (allValues h) N ≤ exp (-c * log N ^ ((1:ℝ) /
        ((h.natDegree:ℝ) * ((h.natDegree:ℝ)-1)))) := by
  have hn : h ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨B,hB,hl⟩ := sharp_lower_all hn hs
  obtain ⟨c,hc,hu⟩ := quasi_upper h hk hi
  refine ⟨c,B,hc,hB,hl.and ?_⟩
  exact hu.mono fun N hN => (delta_mono (values_subset_all h) N).trans hN

/-- Theorem 1(ii) for the full image. -/
theorem symmetry_bounds_all {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (hs : SeriesSymmetry h) :
    (∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      b * (N:ℝ)^(-(1:ℝ) / h.natDegree) ≤ delta (allValues h) N) ∧
    StrongFor (allValues h) :=
  ⟨power_lower_all h hk,StrongFor.mono (symmetry_bounds hk hi hs).2 (values_subset_all h)⟩

theorem strong_vdc_iff_all {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h) :
    StrongFor (allValues h) ↔ SeriesSymmetry h := by
  refine ⟨?_,fun hs => (symmetry_bounds_all hk hi hs).2⟩
  rintro ⟨c,hc,A,hA,hu⟩
  by_contra hs
  obtain ⟨_,B,_,hB,h⟩ := failure_bounds_all hk hi hs
  exact lowerScale_obstruction hB (h.mono fun _ hh => hh.1) hc hA hu

/-- The quasipolynomial upper estimate implies the qualitative
van der Corput property independently of symmetry. -/
theorem vdc_of_intersective {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) : VanDerCorput (values h) := by
  obtain ⟨c,hc,hu⟩ := quasi_upper h hk hi
  have hk' : 1 < (h.natDegree:ℝ) := by exact_mod_cast hk
  have hd : 0 < (1:ℝ) / ((h.natDegree:ℝ) * ((h.natDegree:ℝ)-1)) := by
    have ht := sub_pos.mpr hk'
    positivity
  have ht := tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
    ((tendsto_rpow_atTop hd).comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => le_delta fun _ _ hw => hw.nonneg) hu

end Intersective
