import Intersective.PrimeFiniteParseval

/-!
# Appendix B. The second moment of the errors in residue classes

In the Parseval estimate the number of characters cancels the factor 1/φ(M).
Both the character contribution and the term (log M)² are uniform
for M ≤ N^(2/3) and |η| ≤ N^(-1/2).
-/
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Intersective.Shifted

theorem residue_error_sq_of_character {M N : ℕ} [NeZero M] {H η E : ℝ}
    (hH : 0 < H) (hc : ∀ χ : DirichletCharacter ℂ M,
      ‖(∑ n ∈ range (N+1), term H η n * χ n) - (if χ = 1 then integral H η else 0)‖ ≤ E) :
    (∑ u : ZMod M, ‖residueError N H η u‖^2) ≤ E^2 + (Real.log M)^2 := by
  apply (residue_error_parseval N hH η).trans
  apply add_le_add _ le_rfl
  have hm : 0 < (M.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (g := fun _ : DirichletCharacter ℂ M => E^2) (fun χ _ =>
      pow_le_pow_left₀ (norm_nonneg _) (by rw [character_residue_error];exact hc χ) 2))
        (by positivity : (0:ℝ) ≤ 1 / M.totient)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  field_simp

private theorem combine_residue_error {H ε L y : ℝ} (hH : 1 ≤ H) (hy : 1 ≤ y)
    (hL : 0 ≤ L) (hl : L ≤ H^(ε/4)) (h2 : 2 * H^(1+ε/2) ≤ H^(1+ε)) :
    (H^(1/2+ε/4) * √y)^2 + L^2 ≤ H^(1+ε) * y := by
  have hp := zero_lt_one.trans_le hH
  have hy0 := zero_le_one.trans hy
  have hL' : L^2 ≤ H^(1+ε/2) * y := by
    refine (pow_le_pow_left₀ hL hl 2).trans ?_
    rw [← rpow_mul_natCast hp.le]
    exact (rpow_le_rpow_of_exponent_le hH
      (show ε/4 * (↑(2:ℕ):ℝ) ≤ 1+ε/2 by push_cast; linarith)).trans
        (le_mul_of_one_le_right (by positivity) hy)
  rw [mul_pow,sq_sqrt hy0,← rpow_mul_natCast hp.le,
    show (1/2+ε/4) * (↑(2:ℕ):ℝ) = 1+ε/2 by push_cast; ring]
  linarith only [hL',mul_le_mul_of_nonneg_right h2 hy0]

/-- A second moment bound from (7), including all residue classes. -/
theorem residue_error_sq (hS : SmoothedCharacter) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (M : ℕ) [NeZero M], (M:ℝ) ≤ (N:ℝ)^(2/3:ℝ) →
      ∀ η : ℝ, |η| ≤ (N:ℝ)^(-(1/2:ℝ)) →
        (∑ u : ZMod M, ‖residueError N (height N) η u‖ ^ 2) ≤
          (height N)^(1+ε) * (1+height N*|η|) := by
  have he' : 0 < ε/4 := by positivity
  filter_upwards [hS _ he',small_powers he',height_tendsto.eventually_ge_atTop 1,
    height_tendsto.eventually (absorb (by linarith : 1+ε/2 < 1+ε) 2),
    eventually_ge_atTop 1] with N hχ hsmall hH h2 hN M hM hu η hη
  have hm := NeZero.pos M
  have hMN : (M:ℝ) ≤ (N:ℝ) := hu.trans (rpow_le_self_of_one_le
    (by exact_mod_cast hN) (by norm_num))
  have hp := zero_lt_one.trans_le hH
  exact (residue_error_sq_of_character hp (hχ M hm hu η hη)).trans
    (combine_residue_error hH (le_add_of_nonneg_right (by positivity))
      (log_nonneg (by exact_mod_cast hm)) (hsmall M hm hMN).2 h2)

end Intersective.Shifted
