import Intersective.DivisorWeights

/-! The divisor weights from Section 5 in the notation of the
Fan–Lott Gaussian construction. -/
open Finset
noncomputable section
namespace Squares

abbrev mobiusWeight := Intersective.divisorWeight

theorem sum_mobiusWeight (V : ℕ) (b : ℕ → ℝ) (hV : 1 ≤ V) (hb : b 1 = 1) :
    (∑ v ∈ Icc 1 V, mobiusWeight V b v) = 1 :=
  Intersective.divisorWeight_one hV hb

theorem sum_mul_abs_mobiusWeight_le (V : ℕ) (b : ℕ → ℝ)
    (hb : ∀ d, 0 < d → 0 ≤ b d ∧ b d ≤ 1) :
    (∑ v ∈ Icc 1 V, (v:ℝ)*|mobiusWeight V b v|) ≤ (V:ℝ)^2 := by
  refine le_trans (sum_le_sum (g := fun _ => (V:ℝ)) ?_) ?_
  · intro v hv
    have hv' : 0 < v := (mem_Icc.mp hv).1
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (v:ℝ))).mp
      (Intersective.divisorWeight_bound V hv' hb)
  · simp [Nat.card_Icc, sq]

end Squares
