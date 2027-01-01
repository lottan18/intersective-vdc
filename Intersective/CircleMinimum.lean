import Intersective.Witness

/-! # The least constant in the normalization in Proposition 5.3 -/
noncomputable section
open Real Finset
namespace Intersective.SectionFive

/-- The real part is a finite cosine polynomial. It assumes its minimum
on the unit interval, giving the least admissible correction. -/
theorem least_constant {S : Finset ℕ} (a : ℕ → ℝ) :
    let P := cosineSum S id a 0
    ∃ E : ℝ, IsLeast {e : ℝ | 0 ≤ e ∧ ∀ x, -e ≤ P x} E := by
  intro P
  have hcont : Continuous P := by unfold P cosineSum; fun_prop
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) hcont.continuousOn
  have hper (t : ℝ) : P (Int.fract t) = P t := by
    unfold P cosineSum
    refine congrArg (0 + ·) (sum_congr rfl fun n _ => congrArg (a n * ·) ?_)
    rw [Int.fract, show 2 * π * ((id n:ℕ):ℝ) * (t - (⌊t⌋:ℝ)) =
      2 * π * ((id n:ℕ):ℝ) * t - ((↑n * ⌊t⌋:ℤ):ℝ) * (2 * π) by
      simp only [id_eq,Int.cast_mul,Int.cast_natCast]; ring]
    exact cos_sub_int_mul_two_pi _ _
  refine ⟨max 0 (-P x),⟨le_max_left _ _,?_⟩,?_⟩
  · intro t
    have hm : P x ≤ P (Int.fract t) :=
      hmin (show Int.fract t ∈ Set.Icc (0:ℝ) 1 from
        ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
    rw [hper] at hm
    linarith [le_max_right (0:ℝ) (-P x)]
  · rintro e ⟨he,hb⟩
    exact max_le he (by linarith [hb x])

/-- The witness is exactly (E + P(θ))/(E + P(0)). -/
theorem witness_minimum (F : Set ℤ) (N : ℕ) (a : ℕ → ℝ)
    (h0 : 0 < cosineSum (freqs F N) id a 0 0) :
    let P := cosineSum (freqs F N) id a 0
    ∃ E : ℝ, IsLeast {e : ℝ | 0 ≤ e ∧ ∀ x, -e ≤ P x} E ∧
      Witness F N (E / (E + P 0)) (fun n => a n / (E + P 0)) ∧
      ∀ θ, cosineSum (freqs F N) id (fun n => a n / (E + P 0)) (E / (E + P 0)) θ =
        (E + P θ) / (E + P 0) := by
  intro P
  obtain ⟨E,hE⟩ := least_constant (S := freqs F N) a
  have hpos : 0 < E + P 0 := add_pos_of_nonneg_of_pos hE.1.1 h0
  have heq (θ : ℝ) :
      cosineSum (freqs F N) id (fun n => a n / (E + P 0)) (E / (E + P 0)) θ =
        (E + P θ) / (E + P 0) := by
    rw [cosineSum, add_div]
    simp only [P,cosineSum,zero_add,div_mul_eq_mul_div,sum_div]
  refine ⟨E,hE,⟨?_,?_⟩,heq⟩
  · intro θ
    rw [heq]
    exact div_nonneg (by have : -E ≤ P θ := hE.1.2 θ; linarith) hpos.le
  · rw [heq,div_self hpos.ne']

end Intersective.SectionFive
