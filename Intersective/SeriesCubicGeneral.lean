import Intersective.SeriesLift

/-!
# Corollary 1.1. Paths for intersective cubics

A repeated factor has degree one. At the root z of the remaining linear
factor we either have a triple root, with paths z+t and z−t, or a simple
root, where the inverse constructed in Section 9 applies.
-/

open Polynomial
noncomputable section
namespace Intersective
variable {h : ℤ[X]} {p : ℕ} [Fact p.Prime]

/-- The pair z+t, z−t for a triple root of a cubic. -/
lemma triple_root_paths {z c : ℤ_[p]} (hc : c ≠ 0)
    (he : aeval (C z + X) h = C c * X^3) :
    OppositeSeries h (PowerSeries.C z + PowerSeries.X) (PowerSeries.C z - PowerSeries.X) := by
  have hv (Y : PowerSeries ℤ_[p]) : aeval (PowerSeries.C z + Y) h = PowerSeries.C c * Y^3 := by
    rw [SeriesExpansion.translate,he,map_mul,map_pow,aeval_C,aeval_X]
    rfl
  have hz : aeval z h = 0 := by
    have h0 := hv 0
    rw [add_zero,SeriesExpansion.aeval_hom,zero_pow (by decide : 3 ≠ 0),mul_zero] at h0
    exact (map_eq_zero_iff _ PowerSeries.C_injective).mp h0
  refine ⟨by simpa using hz,by simpa using hz,?_,?_⟩
  · rw [sub_eq_add_neg,hv,hv]
    ring
  · rw [hv]
    exact mul_ne_zero ((map_ne_zero_iff _ PowerSeries.C_injective).mpr hc)
      (pow_ne_zero _ PowerSeries.X_ne_zero)

/-- The two possibilities at the root of cX+d. -/
lemma split_cubic_paths {a b c d : ℤ} (ha : a ≠ 0) (hc : IsUnit (c : ℤ_[p])) :
    SeriesSymmetricAt ((C a * X + C b)^2 * (C c * X + C d)) p := by
  obtain ⟨z,hz⟩ := hc.dvd (a := -(d : ℤ_[p]))
  have hz' : (c : ℤ_[p]) * z + d = 0 := by rw [← hz,neg_add_cancel]
  have hi (v : ℤ) : algebraMap ℤ ℤ_[p][X] v = C (v : ℤ_[p]) := by simp
  by_cases hG : (a : ℤ_[p]) * z + b = 0
  · have hne : (a : ℤ_[p])^2 * c ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr ha)) hc.ne_zero
    refine ⟨_,_,triple_root_paths (z := z) hne ?_⟩
    have he (A B : ℤ) (hAB : (A : ℤ_[p])*z + B = 0) :
        aeval (C z + X) (C A * X + C B) = C (A : ℤ_[p]) * X := by
      rw [map_add,map_mul,aeval_C,aeval_X,aeval_C,hi,hi,mul_add,add_right_comm,
        ← map_mul, ← map_add,hAB,map_zero,zero_add]
    rw [map_mul,map_pow,he _ _ hG,he _ _ hz',map_mul,map_pow]
    ring
  · apply seriesSymmetricAt_of_simple_root (z := z)
    · simp [hz']
    · simpa [derivative_mul,hz'] using mul_ne_zero (pow_ne_zero 2 hG) hc.ne_zero

/-- The arithmetic part of Corollary 1.1, using the explicit series in both cases. -/
theorem intersective_cubic_paths (hd : h.natDegree = 3) (hi : Counting.IsIntersective h) :
    SeriesSymmetry h := by
  by_cases hs : Counting.IsSimple h
  · exact ⟨0,fun p _ _ => squarefree_series_strong hi hs p⟩
  have hn : h ≠ 0 := by intro he; simp [he] at hd
  obtain ⟨g,u,hg,hf⟩ := Counting.repeated_factor hn hs
  have hne : g^2 * u ≠ 0 := hf ▸ hn
  rw [hf, natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    natDegree_pow] at hd
  obtain ⟨a,ha,b,hg'⟩ := natDegree_eq_one.mp (show g.natDegree = 1 by omega)
  obtain ⟨c,hc,d,hu'⟩ := natDegree_eq_one.mp (show u.natDegree = 1 by omega)
  rw [← hg', ← hu'] at hf
  rw [hf]
  refine ⟨c.natAbs,?_⟩
  intro p hp hlarge
  apply split_cubic_paths ha
  rw [← residue_ne_zero_iff_unit,map_intCast,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have : p ∣ c.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  exact hlarge.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) this)

end Intersective
