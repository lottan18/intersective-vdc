import Intersective.PrimeCRTProduct

/-! # Section 10.1 and Appendix B. Squarefree denominators

The weighted average gives the local factor S₁ when the prime divides
the dilation and S₀ otherwise. Replacing the weight U by U−1 leaves
the same calculation, with S₁−S₀ in place of S₁. If a prime divides
the dilation but not the denominator, U has mean one and U−1 has
mean zero. -/

set_option maxHeartbeats 800000
noncomputable section
open Finset
namespace Intersective.Shifted

variable {a : ℤ} {q d : ℕ} {A : ℕ → ℕ}

private theorem prod_extend {S T : Finset ℕ} (h : S ⊆ T) (f : ℕ → ℂ) :
    (∏ s ∈ T, if s ∈ S then f s else 1) = ∏ s ∈ S, f s := by
  rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr h]

/-- Split the factors from the denominator and those from the excess
primes of d. The same local characters work for all d. -/
theorem coeff_prod (W : (s : ℕ) → ZMod s → ℝ) (hd : Squarefree d) (hq : Squarefree q)
    (hφ : ∀ x : ZMod q, phase a q x =
      ∏ p ∈ q.primeFactors, phase (A p) p (ZMod.cast x)) :
    coeff W a q d =
      (∏ p ∈ d.primeFactors \ q.primeFactors, unitMean p (fun y => (W p (y-1) : ℂ))) *
      ∏ p ∈ q.primeFactors, if p ∣ d then
        unitMean p (fun y => (W p (y-1) : ℂ) * phase (A p) p (y-1))
        else S0 p (A p) := by
  let M := d.lcm q
  have hM : Squarefree M := squarefree_lcm hd hq
  have hMd : d ∣ M := Nat.dvd_lcm_left _ _
  have hMq : q ∣ M := Nat.dvd_lcm_right _ _
  have hsubd := Nat.primeFactors_mono hMd hM.ne_zero
  have hsubq := Nat.primeFactors_mono hMq hM.ne_zero
  let f (p : ℕ) (t : ZMod p) : ℂ :=
    (if p ∈ d.primeFactors then (W p t : ℂ) else 1) *
    (if p ∈ q.primeFactors then phase (A p) p t else 1)
  have hs : M.primeFactors \ q.primeFactors = d.primeFactors \ q.primeFactors := by
    ext p
    simp only [M, primeFactors_lcm hd.ne_zero hq.ne_zero, mem_sdiff, mem_union]
    tauto
  calc
    _ = unitMean M (fun y => ∏ p ∈ M.primeFactors, f p (ZMod.cast (y-1))) := by
        apply congrArg (unitMean M)
        funext y
        unfold f
        rw [prod_mul_distrib, prod_extend hsubd (fun p => (W p (ZMod.cast (y-1)) : ℂ)),
          prod_extend hsubq (fun p => phase (A p) p (ZMod.cast (y-1))), hφ]
        congr 1
        refine prod_congr rfl fun p hp => ?_
        rw [cast_cast (Nat.mem_primeFactors.mp hp).2.1 hMq]
    _ = ∏ p ∈ M.primeFactors, unitMean p (fun y => f p (y-1)) :=
        unitMean_prod_shift hM f
    _ = _ := by
        rw [← prod_sdiff hsubq, hs]
        congr 1
        · refine prod_congr rfl fun p hp => ?_
          obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
          simp only [f, ite_eq_left h₁, ite_eq_right h₂, mul_one]
        · refine prod_congr rfl fun p hp => ?_
          have hmem : p ∈ d.primeFactors ↔ p ∣ d := by
            simp [Nat.mem_primeFactors, Nat.prime_of_mem_primeFactors hp, hd.ne_zero]
          by_cases h : p ∣ d <;> simp only [f, hmem, h, hp, ↓reduceIte, one_mul, S0]

theorem T_prod (hd : Squarefree d) (hq : Squarefree q)
    (hφ : ∀ x : ZMod q, phase a q x =
      ∏ p ∈ q.primeFactors, phase (A p) p (ZMod.cast x)) :
    T a q d = ∏ p ∈ q.primeFactors, if p ∣ d then S1 p (A p) else S0 p (A p) := by
  rw [T, coeff_prod Umod hd hq hφ, prod_eq_one, one_mul]
  · rfl
  · intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1⟩
    exact U_mean

theorem primeFactors_subset_iff (hd : Squarefree d) (hq : q ≠ 0) :
    d.primeFactors ⊆ q.primeFactors ↔ d ∣ q := by
  refine ⟨fun h => ?_, fun h => Nat.primeFactors_mono h hq⟩
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact (prod_dvd_prod_of_subset _ _ (fun p => p) h).trans (Nat.prod_primeFactors_dvd q)

/-- Principal coefficient of the d-th summand in the character expansion. -/
theorem principal_prod (hd : Squarefree d) (hq : Squarefree q)
    (hφ : ∀ x : ZMod q, phase a q x =
      ∏ p ∈ q.primeFactors, phase (A p) p (ZMod.cast x)) :
    principal a q d = if d ∣ q then
      ∏ p ∈ q.primeFactors, if p ∣ d then S1 p (A p) - S0 p (A p) else S0 p (A p)
      else 0 := by
  rw [principal, coeff_prod _ hd hq hφ]
  split
  next h =>
    have hsub := (primeFactors_subset_iff hd hq.ne_zero).mpr h
    rw [sdiff_eq_empty_iff_subset.mpr hsub, prod_empty, one_mul]
    refine prod_congr rfl fun p hp => ?_
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    by_cases hd' : p ∣ d
    · simp only [ite_eq_left hd', Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul,
        unitMean_sub, S1, S0]
    · simp only [ite_eq_right hd']
  next h =>
    have hsub := mt (primeFactors_subset_iff hd hq.ne_zero).mp h
    obtain ⟨p,hp,hq'⟩ := not_subset.mp hsub
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [prod_eq_zero (mem_sdiff.mpr ⟨hp,hq'⟩) U_sub_mean, zero_mul]

theorem exists_factors_principal (_hq : 0 < q) (ha : a.natAbs.Coprime q)
    (hsq : Squarefree q) :
    ∃ S0 S1 : ℕ → ℂ,
      (∀ p ∈ q.primeFactors, ‖S0 p‖ ≤ 2 / (p:ℝ) ∧ ‖S1 p‖ ≤ 4 / (p:ℝ) ∧
        (S1 p).im = 0 ∧ 0 ≤ (S1 p).re) ∧
      (∀ v : ℕ, Squarefree v → T a q v =
        ∏ p ∈ q.primeFactors, if p ∣ v then S1 p else S0 p) ∧
      (∀ d : ℕ, Squarefree d → principal a q d = if d ∣ q then
        ∏ p ∈ q.primeFactors, if p ∣ d then S1 p - S0 p else S0 p
        else 0) := by
  obtain ⟨A,hA,hφ⟩ := phase_prod hsq ha
  refine ⟨fun p => S0 p (A p), fun p => S1 p (A p), ?_,
    fun v hv => T_prod hv hsq hφ, fun d hd => principal_prod hd hsq hφ⟩
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact ⟨S0_bound (hA p hp), S1_bounds (hA p hp)⟩

theorem exists_factors (hq : 0 < q) (ha : a.natAbs.Coprime q)
    (hsq : Squarefree q) :
    ∃ S0 S1 : ℕ → ℂ,
      (∀ p ∈ q.primeFactors, ‖S0 p‖ ≤ 2 / (p:ℝ) ∧ ‖S1 p‖ ≤ 4 / (p:ℝ) ∧
        (S1 p).im = 0 ∧ 0 ≤ (S1 p).re) ∧
      ∀ v : ℕ, Squarefree v → T a q v =
        ∏ p ∈ q.primeFactors, if p ∣ v then S1 p else S0 p := by
  obtain ⟨S0,S1,h,hT,-⟩ := exists_factors_principal hq ha hsq
  exact ⟨S0,S1,h,hT⟩

end Intersective.Shifted
