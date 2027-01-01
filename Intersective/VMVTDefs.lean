import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The critical Vinogradov estimate for zero-based integer intervals -/
noncomputable section
open Finset
namespace Intersective

def CriticalVMVT (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 1 ≤ N →
    let s := d*(d+1)/2
    (#{xy : (Fin s → Fin N) × (Fin s → Fin N) | ∀ j : Fin d,
       (∑ i, ((xy.1 i).val : ℤ)^(j.val+1)) = ∑ i, ((xy.2 i).val : ℤ)^(j.val+1)} : ℝ) ≤
      A * (N:ℝ)^((s:ℝ)+ε)

end Intersective
