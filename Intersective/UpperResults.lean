import Intersective.QuasiWitness
import Intersective.Results

/-! # Consequences of the Section 5 estimate -/

open Filter Polynomial Real
noncomputable section
namespace Intersective

/-- The upper bound uses only intersectivity and the hypothesis on the degree.
The older lower bound here is sharpened in Classification.lean. -/
theorem theorem1_i_of_bad_primes {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (hs : ¬ Symmetry h) (lower : BadPrimeInput h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      exp (-C * lowerScale N) ≤ delta (values h) N ∧
      delta (values h) N ≤ exp (-c * log N ^ ((1:ℝ) /
        ((h.natDegree:ℝ) * ((h.natDegree:ℝ)-1)))) :=
  theorem1_i hk hs (quasi_inputs h hk hi) lower

/-- Applying the Fourier inequality to the Section 5 witness. -/
theorem quasi_differences (h : ℤ[X]) (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, (D (values h) N : ℝ) ≤
      N * exp (-c * log N ^ ((1:ℝ) /
        ((h.natDegree:ℝ) * ((h.natDegree:ℝ)-1)))) := by
  obtain ⟨c,hc,hδ⟩ := quasi_upper h hk hi
  let k : ℝ := h.natDegree
  let α := 1 / (k*(k-1))
  have hk' : 2 ≤ k := by unfold k; exact_mod_cast hk
  have hα : 0 < α := by
    have : 0 < k - 1 := by linarith
    unfold α
    positivity
  have ht : Tendsto (fun N : ℕ => log N ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [hδ, eventually_gt_atTop 0,
    ht.eventually_ge_atTop (log 2 / (c/2))] with N hδN hN htN
  have hx := (div_le_iff₀ (half_pos hc)).mp htN
  calc
    _ ≤ 2 * N * exp (-c * log N ^ α) :=
      (vdc_bound _ N hN).trans (mul_le_mul_of_nonneg_left hδN (by positivity))
    _ = N * (2 * exp (-c * log N ^ α)) := by ring
    _ ≤ N * exp (-(c/2) * log N ^ α) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      conv_lhs => lhs; rw [← exp_log (by norm_num : 0 < (2 : ℝ))]
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith

end Intersective
