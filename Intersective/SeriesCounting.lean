import Intersective.SeriesCubicGeneral
import Intersective.Counting
import Intersective.Results
import Intersective.PairedUpper

/-!
# Theorem 3 and Corollary 1.1. Height proportions and the cubic consequence

For each fixed degree, any property shared by all the squarefree intersective
polynomials fails on at most the exceptional proportion from Theorem 3.
We apply this first to the power series condition, then to both quantitative
consequences of the strong condition.
-/

open Filter Polynomial Finset
noncomputable section
namespace Intersective
namespace Counting
open scoped Classical

/-- Theorem 3. The squarefree proportion for a real height cutoff. -/
theorem squarefree_density (k : ℕ) (hk : 2 ≤ k) :
    (fun H : ℝ => squarefreeProportion k ⌊H⌋₊ - 1) =O[atTop] (fun H : ℝ => 1 / H) :=
  theorem3_real k hk

/-- The proportion of intersective polynomials of degree k and height at most
H failing a specified property. -/
def exceptionalProportion (k H : ℕ) (P : ℤ[X] → Prop) : ℝ :=
  (((family k H).filter (fun h => ¬P h)).card : ℝ) / (family k H).card

lemma exceptional_le {k H : ℕ} (hk : 2 ≤ k) (hH : 1 ≤ H) {P : ℤ[X] → Prop}
    (hP : ∀ h : ℤ[X], h.natDegree = k → IsIntersective h → IsSimple h → P h) :
    exceptionalProportion k H P ≤ countingConstant k / H := by
  have hsub : (family k H).filter (fun h => ¬P h) ⊆ repeatedFamily k H := by
    intro h hm
    obtain ⟨hm,hn⟩ := mem_filter.mp hm
    obtain ⟨hd,_,hi⟩ := mem_family.mp hm
    exact mem_filter.mpr ⟨hm,fun hs => hn (hP h hd hi hs)⟩
  have hl : (H : ℝ)^k ≤ (family k H).card := by
    exact_mod_cast (card_family_lower (H := H) (by omega : 1 ≤ k))
  have hh : 0 < (H:ℝ) := by positivity
  rw [exceptionalProportion,div_le_div_iff₀ ((pow_pos hh k).trans_le hl) hh]
  apply (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card hsub)).trans (card_repeated_le hk H)) hh.le).trans
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact mul_le_mul_of_nonneg_left hl (countingConstant_nonneg k)

lemma exceptional_real {k : ℕ} (hk : 2 ≤ k) {P : ℤ[X] → Prop}
    (hP : ∀ h : ℤ[X], h.natDegree = k → IsIntersective h → IsSimple h → P h) :
    (fun H : ℝ => exceptionalProportion k ⌊H⌋₊ P) =O[atTop] (fun H : ℝ => 1 / H) := by
  apply Asymptotics.IsBigO.of_bound (2 * countingConstant k)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with H hH
  have hH' : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by simp; linarith)
  have h1 : (1 : ℝ) ≤ ⌊H⌋₊ := by exact_mod_cast hH'
  have hl : H ≤ 2 * (⌊H⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one H]
  have hn : 0 ≤ exceptionalProportion k ⌊H⌋₊ P := by unfold exceptionalProportion; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1/H), ← mul_div_assoc, mul_one]
  apply (exceptional_le hk hH' hP).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hl (countingConstant_nonneg k)).trans_eq (by ring)

/-- Almost all intersective polynomials satisfy the strong form of (1.2). -/
theorem almost_all_series (k : ℕ) (hk : 2 ≤ k) :
    (fun H : ℝ => exceptionalProportion k ⌊H⌋₊ SeriesStrongSymmetry) =O[atTop]
      (fun H : ℝ => 1 / H) :=
  exceptional_real hk fun _ _ hi hs => squarefree_series_strong hi hs

/-- Both quantitative estimates hold outside the same exceptional set, with
the degree-uniform exponent 1/(32k⁴). -/
theorem almost_all_bounds (k : ℕ) (hk : 2 ≤ k)
    (hsaving : ∀ h : ℤ[X], h.natDegree = k → SeriesStrongSymmetry h →
      PowerBound h (strongExponent k)) :
    (fun H : ℝ => exceptionalProportion k ⌊H⌋₊
      (fun h => PowerBound h (strongExponent k) ∧ DiffBound h (strongExponent k)))
      =O[atTop] (fun H : ℝ => 1 / H) := by
  apply exceptional_real hk
  intro h hd hi hs
  have hb := hsaving h hd (squarefree_series_strong hi hs)
  exact ⟨hb,hb.difference⟩

theorem almost_all_of_curves (k : ℕ) (hk : 2 ≤ k)
    (schmidt : SchmidtBound) (avg : Paired.AverageEstimate k) :
    (fun H : ℝ => exceptionalProportion k ⌊H⌋₊
      (fun h => PowerBound h (strongExponent k) ∧ DiffBound h (strongExponent k)))
      =O[atTop] (fun H : ℝ => 1 / H) := by
  apply almost_all_bounds k hk
  intro h hd hs
  subst k
  exact theorem2 hk hs.toStrongSymmetry (Paired.arcs_of_curves hk schmidt avg)

end Counting

/-- Corollary 1.1 from the two curve estimates and the explicit formal paths. -/
theorem cubic_saving_of_curves {h : ℤ[X]} (hd : h.natDegree = 3)
    (hi : Counting.IsIntersective h) (schmidt : SchmidtBound) (avg : Paired.AverageEstimate 3) :
    StrongVdC h := by
  have hk : 2 ≤ h.natDegree := by omega
  have hin := Paired.arcs_of_curves hk schmidt (by rwa [hd])
  by_cases hs : Counting.IsSimple h
  · exact ⟨strongExponent h.natDegree,by unfold strongExponent; positivity,
      theorem2 hk (squarefree_series_strong hi hs).toStrongSymmetry hin⟩
  exact (theorem1_ii hk hi (intersective_cubic_paths hd hi).toSymmetry hin).2

end Intersective
