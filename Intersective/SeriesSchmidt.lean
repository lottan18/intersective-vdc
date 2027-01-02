import Intersective.SeriesBounds
import Intersective.SeriesCoordinates
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBridge

/-!
# Appendix D. The plane-curve count from the proved uniform affine Weil bound

Use the coordinate bijection (x,y) ↔ ![x,y]. PaperLib's absolutely
irreducible plane-curve estimate gives the admissible constant 2k²+1.
-/

open Finset Polynomial Real
noncomputable section
namespace Intersective
variable {p : ℕ} [Fact p.Prime]

lemma curve_zero_finset (G : PlanePoly (ZMod p)) :
    MvPolynomial.affineHypersurfaceZeroFinset (ZMod p) G =
      univ.filter (fun v : Fin 2 → ZMod p => MvPolynomial.eval v G = 0) := by
  ext v
  simp [MvPolynomial.affineHypersurfaceZeroFinset]

lemma onCurve_sum_eq (G : PlanePoly (ZMod p)) (f : ZMod p × ZMod p → ℂ) :
    (∑ z ∈ onCurve G, f z) =
      ∑ v ∈ MvPolynomial.affineHypersurfaceZeroFinset (ZMod p) G, f (v 0,v 1) := by
  rw [curve_zero_finset]
  exact onCurve_coordinates G f

lemma onCurve_card_eq (G : PlanePoly (ZMod p)) :
    (onCurve G).card = MvPolynomial.affineHypersurfaceCard (ZMod p) G := by
  rw [MvPolynomial.affineHypersurfaceCard_eq_card_zeroFinset,curve_zero_finset]
  simpa using
    onCurve_coordinates G (fun _ => (1 : ℕ))

/-- The point-count input to the estimate for |Cₚ|, with no external hypothesis. -/
theorem schmidt_bound : SchmidtBound := by
  intro k
  refine ⟨2 * (k : ℝ)^2 + 1, by positivity, ?_⟩
  intro p hp G hG hk
  have ha : G.IsAbsolutelyIrreducible := ⟨hG⟩
  rw [onCurve_card_eq]
  apply (MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_two_mul_sq_sqrt ha).trans
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  have hs := pow_le_pow_left₀ (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hk) 2
  linarith

/-- The pair count of Lemma D.1 for j = 1, using the weaker cutoff |Cₚ| ≥ p/2. -/
theorem series_pair_count (k : ℕ) :
    ∃ X₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (h : ℤ[X]),
      X₀ < p → h.natDegree ≤ k → h.natDegree < p → SeriesSymmetricAt h p → GoodReduction h p →
      let H := h.map (algebraMap ℤ (ZMod p))
      H.derivative ≠ 0 ∧ (p : ℝ) / 2 ≤ (pairSet H).card := by
  obtain ⟨N,hN⟩ := case_four_count schmidt_bound k
  exact ⟨N,fun p _ h hn hk hlt hs => hN p h hn hk hlt hs.toSymmetricAt⟩

end Intersective
