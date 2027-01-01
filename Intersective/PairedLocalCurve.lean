import Intersective.PairedLocalCurveComponents
import Intersective.PairedLocalCurveAverage

/-! # The normalized estimate (F.1) from the bound on nonlinear components -/
open Polynomial Finset MvPolynomial
namespace Intersective

theorem pairAverage_bound_of_phase (k : ℕ)
    (hphase : ∀ {p : ℕ} [Fact p.Prime] {f : MvPolynomial (Fin 2) (ZMod p)},
      f.IsAbsolutelyIrreducible → 2 ≤ f.totalDegree → f.totalDegree ≤ k → 4*k^2 < p →
      ∀ H : Polynomial (ZMod p), 1 ≤ H.natDegree → H.natDegree ≤ k →
      ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f, ZMod.stdAddChar (H.eval (x 0))‖ ≤
        (5/2:ℝ) * k * f.totalDegree * Real.sqrt p) :
    ∀ (p : ℕ) [Fact p.Prime] (h : (ZMod p)[X]),
      4*k^2 < p → h.derivative ≠ 0 → h.natDegree ≤ k →
      ∀ a : ZMod p, a ≠ 0 → ‖pairAverage h a‖ ≤ 6*(k:ℝ)^2*Real.sqrt p / (pairSet h).card := by
  intro p hp h hlarge hd hk
  refine pairAverage_bound_of_components hlarge hd hk ?_
  intro f hf hdeg hv H hpos hbound
  have he : univ.filter (fun x : Fin 2 → ZMod p => MvPolynomial.eval x f = 0) =
      affineHypersurfaceZeroFinset (ZMod p) f := by
    ext x
    simp [mem_affineHypersurfaceZeroFinset_iff]
  rw [he]
  exact curve_sum_of_phase hphase hlarge hf hdeg hv H hpos hbound

end Intersective
