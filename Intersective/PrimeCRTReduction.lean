import Intersective.PrimeCRTCharacters

/-! # Appendix B. Reduction of the shifted sum to character sums

The input is one uniform estimate for the individual Dirichlet characters.
The output is the per-d estimate of the appendix with all dependence on
M and d explicit, including the contribution of the primes dividing M.
-/

noncomputable section
open Finset
open scoped Classical
namespace Intersective.Shifted

variable {M q d : ℕ} {a : ℤ}

theorem primeFactors_log_le (hM : 0 < M) :
    ∑ p ∈ M.primeFactors, Real.log p ≤ Real.log M := by
  have hp : ∀ p ∈ M.primeFactors, (0 : ℝ) < p :=
    fun p h => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  apply Real.log_le_log (prod_pos hp)
  rw [← Nat.cast_prod]
  exact Nat.cast_le.mpr (Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M))

theorem amp_natCast (a : ℤ) (q d : ℕ) {n : ℕ} (hn : 0 < n) :
    amp a q d (n : ZMod (d.lcm q)) =
      (∏ s ∈ d.primeFactors, ((U s (n-1) : ℂ) - 1)) * phase a q ((n-1:ℕ) : ZMod q) := by
  have hm : ((n-1:ℕ) : ZMod (d.lcm q)) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [amp, ← hm, ZMod.cast_natCast (Nat.dvd_lcm_right d q)]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  rw [ZMod.cast_natCast (hd.trans (Nat.dvd_lcm_left d q)), U]

/-- Error from excluding the nonunits in the character expansion. -/
theorem amp_nonunit_error (hq : 0 < q) (hd : Squarefree d) (N : ℕ) (F : ℕ → ℂ)
    (hF : ∀ n ∈ range (N+1), ‖F n‖ ≤ if n.Prime then Real.log n else 0) :
    ‖(∑ n ∈ range (N+1), F n * amp a q d n) -
      ∑ χ : DirichletCharacter ℂ (d.lcm q), c a q d χ *
        (∑ n ∈ range (N+1), F n * χ n)‖ ≤
      2 ^ d.primeFactors.card * Real.log (d.lcm q) := by
  let M := d.lcm q
  have hM : 0 < M := Nat.lcm_pos (Nat.pos_of_ne_zero hd.ne_zero) hq
  let : NeZero M := ⟨hM.ne'⟩
  have hsum :
      (∑ χ : DirichletCharacter ℂ M, c a q d χ * (∑ n ∈ range (N+1), F n * χ n)) =
      ∑ n ∈ range (N+1), F n * (if IsUnit (n : ZMod M) then amp a q d n else 0) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    simp_rw [mul_left_comm _ (F n), ← mul_sum]
    rw [← hat_inversion_all]
    rfl
  rw [hsum, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ range (N+1), if n ∈ M.primeFactors then
          2 ^ d.primeFactors.card * Real.log n else 0 := by
        refine sum_le_sum fun n hn => ?_
        have h := hF n hn
        by_cases hp : n.Prime
        · rw [ite_eq_left hp] at h
          by_cases hm : n ∣ M
          · have hu : ¬IsUnit (n : ZMod M) := by
              simpa only [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd, not_not] using hm
            rw [ite_eq_right hu, mul_zero, sub_zero, norm_mul, mul_comm,
              ite_eq_left (Nat.mem_primeFactors.mpr ⟨hp,hm,hM.ne'⟩)]
            exact mul_le_mul (amp_bound hq _) h (norm_nonneg _) (by positivity)
          · have hu := (ZMod.isUnit_iff_coprime n M).mpr (hp.coprime_iff_not_dvd.mpr hm)
            have hn : n ∉ M.primeFactors := fun hv => hm (Nat.mem_primeFactors.mp hv).2.1
            rw [ite_eq_left hu, sub_self, norm_zero, ite_eq_right hn]
        · rw [ite_eq_right hp] at h
          have hz : F n = 0 := norm_eq_zero.mp (h.antisymm (norm_nonneg _))
          have hn : n ∉ M.primeFactors := fun hv => hp (Nat.prime_of_mem_primeFactors hv)
          rw [hz, zero_mul, zero_mul, sub_zero, norm_zero, ite_eq_right hn]
    _ ≤ _ := by
      rw [sum_ite_mem _ _ (fun n : ℕ => 2 ^ d.primeFactors.card * Real.log n), ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (primeFactors_log_le hM)
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)


/-- The character estimate applied simultaneously, using the ℓ¹ bound. -/
theorem weighted_char_error (hq : 0 < q) (hd : Squarefree d)
    (G : DirichletCharacter ℂ (d.lcm q) → ℂ) (I : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hχ : ∀ χ, ‖G χ - (if χ = 1 then I else 0)‖ ≤ E) :
    ‖(∑ χ, c a q d χ * G χ) - principal a q d * I‖ ≤
      Real.sqrt ((d.lcm q : ℕ) * (5 : ℝ)^d.primeFactors.card / d) * E := by
  have he :
      (∑ χ, c a q d χ * (G χ - (if χ = 1 then I else 0))) =
      (∑ χ, c a q d χ * G χ) - principal a q d * I := by
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true, c_one hq hd]
  rw [← he]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (c_l1 (a := a) hq hd) hE)
  rw [sum_mul]
  refine sum_le_sum fun χ _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hχ χ) (norm_nonneg _)

/-- Appendix B, equation (9), with the modulus lcm(d,q). Apply with
F(n) = Λ′(n) exp(−n/H) e((n−1)η) and I = I(η). -/
theorem char_reduction (hq : 0 < q) (hd : Squarefree d)
    (N : ℕ) (F : ℕ → ℂ) (I : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hF : ∀ n ∈ range (N+1), ‖F n‖ ≤ if n.Prime then Real.log n else 0)
    (hχ : ∀ χ : DirichletCharacter ℂ (d.lcm q),
      ‖(∑ n ∈ range (N+1), F n * χ n) - (if χ = 1 then I else 0)‖ ≤ E) :
    ‖(∑ n ∈ range (N+1), F n * (∏ s ∈ d.primeFactors, ((U s (n-1) : ℂ) - 1)) *
        phase a q ((n-1:ℕ) : ZMod q)) - principal a q d * I‖ ≤
      Real.sqrt ((d.lcm q : ℕ) * (5 : ℝ)^d.primeFactors.card / d) * E +
        2 ^ d.primeFactors.card * Real.log (d.lcm q) := by
  have hsum :
      (∑ n ∈ range (N+1), F n * (∏ s ∈ d.primeFactors, ((U s (n-1) : ℂ) - 1)) *
        phase a q ((n-1:ℕ) : ZMod q)) = ∑ n ∈ range (N+1), F n * amp a q d n := by
    refine sum_congr rfl fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n
      have hz := hF 0 hn
      rw [ite_eq_right Nat.not_prime_zero] at hz
      rw [norm_eq_zero.mp (hz.antisymm (norm_nonneg _)), zero_mul, zero_mul, zero_mul]
    · rw [amp_natCast a q d h, mul_assoc]
  rw [hsum, add_comm (Real.sqrt _ * E)]
  let G (χ : DirichletCharacter ℂ (d.lcm q)) := ∑ n ∈ range (N+1), F n * χ n
  have h₁ := amp_nonunit_error (a := a) hq hd N F hF
  have h₂ := weighted_char_error (a := a) hq hd G I E hE hχ
  apply le_trans _ (add_le_add h₁ h₂)
  simpa only [G, sub_add_sub_cancel] using norm_add_le
    ((∑ n ∈ range (N+1), F n * amp a q d n) - ∑ χ, c a q d χ * G χ)
    ((∑ χ, c a q d χ * G χ) - principal a q d * I)

end Intersective.Shifted
