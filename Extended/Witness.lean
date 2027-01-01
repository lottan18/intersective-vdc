import Extended.ShiftedPrimes

/-! # The normalization at zero and the witness from Section 10.1

The asymptotic at zero is stated for the complex exponential sum.
In the normalized witness the denominator is real because B_H(0) is real.
-/

noncomputable section
open Filter Finset Real
open scoped Topology

namespace Intersective.Shifted

theorem zero_real (N : ℕ) : witnessSum N 0 = ((witnessSum N 0).re : ℂ) := by
  have h : (witnessSum N 0).im = 0 := by
    unfold witnessSum
    rw [regroup]
    simp [term,average,← Complex.ofReal_prod,← Complex.ofReal_mul,← Complex.ofReal_sum]
  exact Complex.ext rfl h

theorem asymptotic_zero (h : TauCeti.GRH) :
    Tendsto (fun N : ℕ => witnessSum N 0 / (height N : ℂ)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/14)).comp height_tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [at_zero (arcs_of_grh h).1 (by norm_num : (0:ℝ) < 1/14),
    height_tendsto.eventually_gt_atTop 0] with N hN hH
  change ‖_‖ ≤ (height N)^(-(1/14:ℝ))
  rw [div_sub_one (by exact_mod_cast hH.ne' : (height N:ℂ) ≠ 0), norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
  refine (div_le_div_of_nonneg_right hN hH.le).trans_eq ?_
  rw [← Real.rpow_sub_one hH.ne']
  norm_num

theorem minimum_witnesses_of_grh (h : TauCeti.GRH) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∃ E : ℝ, IsLeast {e : ℝ | 0 ≤ e ∧ ∀ θ, -e ≤ (witnessSum N θ).re} E ∧
        E ≤ height N^(6/7+ε) ∧
        ∃ b : ℕ → ℝ, Witness primes N (E / (E + (witnessSum N 0).re)) b ∧
          ∀ θ : ℝ, cosineSum (freqs primes N) id b (E / (E + (witnessSum N 0).re)) θ =
            (E + (witnessSum N θ).re) / (E + (witnessSum N 0).re) := by
  obtain ⟨hm,hn⟩ := arcs_of_grh h
  filter_upwards [at_zero_lower hm,uniform_lower hm hn he,height_tendsto.eventually_gt_atTop 0]
    with N h0 hb hH
  exact least_normalized_sum N (by positivity) (by linarith) hb

/-- One can also use the explicit upper bound for E in place of E. -/
theorem witnesses_of_grh (h : TauCeti.GRH) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, let E := height N^(6/7+ε)
    ∃ b : ℕ → ℝ, Witness primes N (E / (E + (witnessSum N 0).re)) b ∧
      ∀ θ : ℝ, cosineSum (freqs primes N) id b (E / (E + (witnessSum N 0).re)) θ =
        (E + (witnessSum N θ).re) / (E + (witnessSum N 0).re) := by
  obtain ⟨hm,hn⟩ := arcs_of_grh h
  filter_upwards [at_zero_lower hm,uniform_lower hm hn he,height_tendsto.eventually_gt_atTop 0]
    with N h0 hb hH
  exact normalized_sum N (by positivity) (by linarith) hb

end Intersective.Shifted
