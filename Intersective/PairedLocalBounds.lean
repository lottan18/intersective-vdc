import Intersective.PairedLocal
import Intersective.SeriesBounds
import Intersective.QuasiCN

/-! # The local construction with only the cited curve estimates as inputs -/
noncomputable section
open Polynomial Finset
namespace Intersective.Paired

theorem local_family_of_bounds {h : ℤ[X]} {B : Finset ℕ}
    (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h)
    (hgood : ∀ (p : ℕ) [Fact p.Prime], p ∉ B → SymmetricAt h p)
    (schmidt : SchmidtBound) (bombieri : ChalkSmithEstimate) :
    let k : ℝ := h.natDegree
    ∃ F : Family, Growth h.natDegree F ∧ LocalEstimates h F B (k * max (k+1) (k^3)) := by
  refine local_family hk hi hgood (by positivity) (chenNechaev (by omega)) ?_
  obtain ⟨X₀,hX⟩ := case_four_bounds schmidt bombieri h.natDegree
  refine ⟨max X₀ h.natDegree,?_⟩
  intro p hp hlarge hs hg
  obtain ⟨hXp,hkp⟩ := max_lt_iff.mp hlarge
  exact hX p h hXp le_rfl hkp hs hg

end Intersective.Paired
