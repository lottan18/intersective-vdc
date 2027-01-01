import Intersective.PowerUpper
import Intersective.SharpLower
import Intersective.UpperResults

/-! # The classification in the power series formulation of Section 1

The lower estimate uses a single sector comparison for the retained
frequencies, with the supply of primes from the polynomial version of
Chebotarev. No estimates or density assumptions occur in the statements.
-/
noncomputable section
open Polynomial Real Filter
namespace Intersective

/-- Theorem 1(i). -/
theorem failure_bounds {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (hs : ¬SeriesSymmetry h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      exp (-C * (log N) ^ ((2:ℝ)/3)) ≤ delta (values h) N ∧
      delta (values h) N ≤ exp (-c * log N ^ ((1:ℝ) /
        ((h.natDegree:ℝ) * ((h.natDegree:ℝ)-1)))) := by
  obtain ⟨B,hB,hl⟩ := sharp_lower hk hi hs
  obtain ⟨c,hc,hu⟩ := quasi_upper h hk hi
  exact ⟨c,B,hc,hB,hl.and hu⟩

theorem sharpScale_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (log N) ^ ((2:ℝ)/3) ≤ η * log N := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [lowerScale_small hη, ht.eventually_ge_atTop (exp 1)] with N h hN
  change exp 1 ≤ log N at hN
  have hp := (exp_pos 1).trans_le hN
  have hq : 1 ≤ log (log N) := (le_log_iff_exp_le hp).mpr hN
  exact le_trans (Real.rpow_le_rpow hp.le (le_mul_of_one_le_right hp.le hq)
    (by norm_num : (0:ℝ) ≤ 2/3)) h

/-- A uniform lower estimate at the scale of Theorem 1(i)
rules out every power saving, even with an implied constant. -/
theorem lowerScale_obstruction {F : Set ℤ} {B c A : ℝ} (hB : 0 < B)
    (hb : ∀ᶠ N : ℕ in atTop, exp (-B * (log N) ^ ((2:ℝ)/3)) ≤ delta F N)
    (hc : 0 < c) (hA : 0 < A) :
    ¬∀ᶠ N : ℕ in atTop, delta F N ≤ A * (N:ℝ)^(-c) := by
  intro hu
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN,h₁,h₂,h₃,h₄⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hu.and
    (hb.and ((sharpScale_small (by positivity : 0 < c/(2*B))).and
      (ht.eventually_gt_atTop (2 * log A / c)))))).exists
  have he := h₂.trans h₁
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ) < N), ← Real.exp_log hA, ← Real.exp_add, exp_le_exp] at he
  change 2 * log A / c < log N at h₄
  have h₅ : B * (log N) ^ ((2:ℝ)/3) ≤ c/2 * log N := by
    refine (mul_le_mul_of_nonneg_left h₃ hB.le).trans_eq ?_
    field_simp
  linarith [(div_lt_iff₀ hc).mp h₄]

/-- An intersective polynomial of degree at least two is strongly van der
Corput precisely when the two formal paths in the symmetry condition exist. -/
theorem strong_vdc_iff {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) : StrongVdC h ↔ SeriesSymmetry h := by
  refine ⟨?_, fun hs => (symmetry_bounds hk hi hs).2⟩
  rintro ⟨c,hc,A,hA,hu⟩
  by_contra hs
  obtain ⟨_,B,_,hB,h⟩ := failure_bounds hk hi hs
  exact lowerScale_obstruction hB (h.mono fun _ hh => hh.1) hc hA hu

end Intersective
