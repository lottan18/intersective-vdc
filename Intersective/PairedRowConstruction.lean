import Intersective.PairedRowAverage
import Intersective.PowerUpper

/-!
# Sections 7 and 8 with the ordered pairs retained

The family below has the two-row formulas, the exact cardinalities
and the pointwise conjugacy (7.1). The very same family satisfies the
complete sum estimate used in the power bound.
-/
noncomputable section
open Polynomial Finset Real
namespace Intersective.Paired

/-- Use the formal paths outside B, keeping both entries in every pair.
When B is empty the smallness condition is automatic. -/
theorem ordered_construction {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) (hi : Counting.IsIntersective h) (B : Finset ℕ)
    (hgood : ∀ (p : ℕ) [Fact p.Prime], p ∉ B → SeriesSymmetricAt h p) :
    let k : ℝ := h.natDegree
    let C := k * max (k+1) (k^3)
    ∃ (F : Family) (X₀ : ℕ), RowPairs h F B X₀ ∧ Growth h.natDegree F ∧
      LocalEstimates h F B C ∧ Factors h F (T h F) ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ 1/(4*k) → quasiA k C * σ * badSum B k σ ≤ 1/2 →
        CompleteControl h (T h F) σ ∧ PowerBound h (σ / (8*k^3)) := by
  intro k C
  have hC : 0 ≤ C := by unfold C k; positivity
  have hcn : ChenNechaev h.natDegree C := chenNechaev (by omega)
  obtain ⟨N,hN⟩ := case_four_of_average schmidt_bound h.natDegree (pair_average_estimate _)
  obtain ⟨F,g,loc,X₀,R⟩ := ordered_family hk hi (B := B)
    (fun p _ hb => (hgood p hb).toSymmetricAt) hC hcn (by
      refine ⟨max N h.natDegree,?_⟩
      intro p hp hx hs hg
      obtain ⟨hNp,hkp⟩ := max_lt_iff.mp hx
      exact hN p h hNp le_rfl hkp hs hg)
  have fac : Factors h F (T h F) := T_factors_progressions h g
  refine ⟨F,X₀,R,g,loc,fac,?_⟩
  intro σ hs hu hsmall
  have est := complete_control hk ha hC hcn g loc fac hs hu hsmall
  exact ⟨est,power_sigma hk hs hu (power_arcs hk ha g hs.le est).powerEstimates⟩

end Intersective.Paired
