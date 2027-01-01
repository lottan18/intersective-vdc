import Intersective.CurvePhase
import Intersective.PairedLocalCurve
import Intersective.SeriesSchmidt
import Intersective.SeriesCounting

/-! # The power saving for polynomials satisfying the symmetry condition

The finite-field estimates are proved in Lean. The results below take
only the polynomial hypotheses in the introduction.
-/
noncomputable section
open Polynomial Filter
namespace Intersective

/-- Corollary F.1 with the explicit constant, for the whole set of pairs. -/
theorem pair_average_estimate (k : ℕ) : Paired.AverageEstimate k :=
  pairAverage_bound_of_phase k (MvPolynomial.norm_sum_phase_of_isAbsolutelyIrreducible (k := k))

/-- The input to the circle criterion in Sections 7 and 8. -/
theorem power_arc_inputs {h : ℤ[X]} (hk : 2 ≤ h.natDegree) : PowerArcInputs h :=
  Paired.arcs_of_curves hk schmidt_bound (pair_average_estimate _)

/-- Theorem 1(ii), including the greedy lower bound. -/
theorem symmetry_bounds {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (hs : SeriesSymmetry h) :
    (∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      b * (N:ℝ) ^ (-(1:ℝ) / h.natDegree) ≤ delta (values h) N) ∧ StrongVdC h :=
  theorem1_ii hk hi hs.toSymmetry (power_arc_inputs hk)

/-- Theorem 2. The strong symmetry condition allows σ = 1/(4k). -/
theorem strong_upper {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hs : SeriesStrongSymmetry h) :
    PowerBound h (strongExponent h.natDegree) :=
  theorem2 hk hs.toStrongSymmetry (power_arc_inputs hk)

/-- Corollary 1.1. -/
theorem squarefree_upper {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h)
    (hs : Counting.IsSimple h) : PowerBound h (strongExponent h.natDegree) :=
  strong_upper hk (squarefree_series_strong hi hs)

/-- Theorem 4, using the paths at the simple or triple root. -/
theorem cubic_upper {h : ℤ[X]} (hd : h.natDegree = 3) (hi : Counting.IsIntersective h) :
    StrongVdC h :=
  cubic_saving_of_curves hd hi schmidt_bound (pair_average_estimate 3)

/-- Corollary 1.2(i)–(iii). -/
theorem polynomial_differences {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) :
    (SeriesSymmetry h → ∃ c : ℝ, 0 < c ∧ DiffBound h c) ∧
    (SeriesStrongSymmetry h → DiffBound h (strongExponent h.natDegree)) ∧
    (h.natDegree = 3 → ∃ c : ℝ, 0 < c ∧ DiffBound h c) :=
  ⟨fun hs => (symmetry_bounds hk hi hs).2.difference,
   fun hs => (strong_upper hk hs).difference,
   fun hd => (cubic_upper hd hi).difference⟩

theorem almost_all_savings (k : ℕ) (hk : 2 ≤ k) :
    (fun H : ℝ => Counting.exceptionalProportion k ⌊H⌋₊
      (fun h => PowerBound h (strongExponent k) ∧ DiffBound h (strongExponent k)))
      =O[atTop] (fun H : ℝ => 1 / H) :=
  Counting.almost_all_of_curves k hk schmidt_bound (pair_average_estimate _)

end Intersective
