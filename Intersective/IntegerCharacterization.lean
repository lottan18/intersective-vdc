import Intersective.IntegerLinear

/-! # The two qualitative characterizations for both choices of domain

For any nonconstant polynomial, the van der Corput criterion is
intersectivity. The strong criterion requires symmetry as well.
-/
noncomputable section
open Polynomial
namespace Intersective

theorem van_der_corput_iff {h : ℤ[X]} (hk : 0 < h.natDegree) :
    VanDerCorput (values h) ↔ Counting.IsIntersective h := by
  refine ⟨fun hv => vdc_implies_intersective (hv.mono (values_subset_all h)),?_⟩
  intro hi
  by_cases hd : h.natDegree = 1
  · exact StrongFor.vdc ⟨1,one_pos,linear_upper hd hi⟩
  exact vdc_of_intersective (by omega) hi

theorem van_der_corput_iff_all {h : ℤ[X]} (hk : 0 < h.natDegree) :
    VanDerCorput (allValues h) ↔ Counting.IsIntersective h :=
  ⟨vdc_implies_intersective,fun hi =>
    ((van_der_corput_iff hk).mpr hi).mono (values_subset_all h)⟩

theorem strong_vdc_characterization {h : ℤ[X]} (hk : 0 < h.natDegree) :
    StrongVdC h ↔ Counting.IsIntersective h ∧ SeriesSymmetry h := by
  constructor
  · intro hs
    have hi := (van_der_corput_iff hk).mp (StrongFor.vdc hs)
    refine ⟨hi,?_⟩
    by_cases hd : h.natDegree = 1
    · exact ⟨0,fun p _ _ => linear_strong_symmetry hd hi p⟩
    exact (strong_vdc_iff (by omega) hi).mp hs
  · rintro ⟨hi,hs⟩
    by_cases hd : h.natDegree = 1
    · exact ⟨1,one_pos,linear_upper hd hi⟩
    exact (strong_vdc_iff (by omega) hi).mpr hs

theorem strong_vdc_characterization_all {h : ℤ[X]} (hk : 0 < h.natDegree) :
    StrongFor (allValues h) ↔ Counting.IsIntersective h ∧ SeriesSymmetry h := by
  constructor
  · intro hs
    have hi := vdc_implies_intersective hs.vdc
    refine ⟨hi,?_⟩
    by_cases hd : h.natDegree = 1
    · exact ⟨0,fun p _ _ => linear_strong_symmetry hd hi p⟩
    exact (strong_vdc_iff_all (by omega) hi).mp hs
  · intro hi
    exact StrongFor.mono ((strong_vdc_characterization hk).mpr hi) (values_subset_all h)

end Intersective
