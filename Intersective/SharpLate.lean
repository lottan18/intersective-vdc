import Intersective.SharpRate
import Intersective.Product
import Intersective.Witness

/-! # The late-time estimate after one walk on the finite grids -/

noncomputable section
open Finset Real Squares.LowerAnalytic
namespace Intersective.Sharp

/-- By time `2^m log(2N)` every exponential multiplier is at most
`1 / (2N)`. The total tail is then at most the constant coefficient. -/
theorem late {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) {N m : ℕ}
    (hN : 0 < N) (hl : N < (∏ p ∈ P, p)^m)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 N) {a : ℕ → ℝ} {a₀ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha : ∀ n ∈ S, |a n| ≤ 2 * a₀) :
    (exponentialPolynomial S a (fun n => ∑ p ∈ P, rate p m 1 n) a₀
      (((2:ℝ)^m * log (2*(N:ℝ)) : ℝ) : ℂ)).re ≤ 2 * a₀ := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [exponentialPolynomial_real]
  refine Squares.LowerBound.average_le_two_constant_of_small_tail _ _ _ _ (1/(2:ℝ)^m) _
    ha₀ (mul_nonneg (by positivity) (log_nonneg (by linarith))) ha ?_ ?_
  · intro n h
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (hS h)
    exact rate_bound hp hn₁ (hn₂.trans_lt hl)
  · have hcard : S.card ≤ N := by simpa [Nat.card_Icc] using card_le_card hS
    rw [neg_mul, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul,
      exp_neg, exp_log (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) zero_le_two

end Intersective.Sharp
