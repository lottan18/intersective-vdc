import Intersective.QuasiCRT
import Intersective.QuasiUpperScale

/-! # The sector estimate at the cutoffs of Section 6 -/
noncomputable section
open Real Polynomial
namespace Intersective

theorem QuasiRange.complete_cut {h₀ : ℤ[X]} {A c₀ b : ℝ} {N q : ℕ} {a : ℤ}
    [NeZero q] (H : QuasiRange h₀.natDegree A c₀ (log N) b) (D : QuasiCut h₀ N b)
    (hi : Counting.IsIntersective h₀) (hCN : ChenNechaev h₀.natDegree A)
    (hcop : a.natAbs.Coprime q) (hqL : log q ≤ log N) :
    let V := quasiV h₀.natDegree (quasiX h₀ N)
    let σ := c₀ / (log N) ^ (1/(h₀.natDegree:ℝ))
    ∃ Z z : ℂ, ‖quasiC h₀ hi ⌊V⌋₊ σ a q - Z‖ ≤ V^(-(σ/2)) ∧
      z ∈ quarterSector ∧
      ‖Z-z‖ ≤ h₀.leadingCoeff.natAbs * (quasiQ h₀.natDegree (log N))^(-(σ/(2*(h₀.natDegree:ℝ)))) :=
  H.complete hi hCN hcop hqL D.Vlog D.Vpos

end Intersective
