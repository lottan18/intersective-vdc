import Intersective.PairedDefs

/-! # Section 7.2. Divisor weights

The shift by one in (7.10) makes the coefficient of the unrestricted
complete sum vanish. The λ weights are the same finite Möbius inversion
as in Section 5.
-/
noncomputable section
open Finset Real
namespace Intersective.Paired

@[simp] theorem b_one (σ : ℝ) : b σ 1 = 1 := by simp [b]

theorem b_nonneg (σ : ℝ) (d : ℕ) : 0 ≤ b σ d := by
  exact prod_nonneg fun _ _ => by positivity

theorem b_le_one {σ : ℝ} (hσ : 0 ≤ σ) (d : ℕ) : b σ d ≤ 1 := by
  refine prod_le_one₀ (fun _ _ => by positivity) ?_
  intro p hp
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) (Nat.cast_nonneg _))

theorem b_pow {p : ℕ} (hp : p.Prime) (σ : ℝ) (j : ℕ) :
    b σ (p^j) = (p:ℝ)^(-σ * ((j-1 : ℕ):ℝ)) := by
  by_cases hj : j = 0
  · simp [hj]
  simp [b, Nat.primeFactors_pow p hj, hp.primeFactors, hp.factorization_pow]

theorem b_succ {p : ℕ} (hp : p.Prime) (σ : ℝ) (j : ℕ) :
    b σ (p^(j+1)) = (p:ℝ)^(-σ * j) := by simp [b_pow hp]

theorem b_squarefree {d : ℕ} (hd : Squarefree d) (σ : ℝ) : b σ d = 1 := by
  apply prod_eq_one
  intro p _
  simp [Nat.sub_eq_zero_of_le ((Nat.squarefree_iff_factorization_le_one hd.ne_zero).mp hd p)]

/-- The last entry in the second row of the table following (7.10). -/
theorem b_radical {d : ℕ} (hd : d ≠ 0) (σ : ℝ) :
    b σ d = ((d / ∏ p ∈ d.primeFactors, p : ℕ) : ℝ) ^ (-σ) := by
  have hp : 0 < ∏ p ∈ d.primeFactors, p :=
    prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  have he : d / (∏ p ∈ d.primeFactors, p) = ∏ p ∈ d.primeFactors, p ^ (d.factorization p - 1) := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [Nat.div_mul_cancel (Nat.prod_primeFactors_dvd _), ← prod_mul_distrib]
    refine (Nat.prod_primeFactors_pow_factorization hd).trans ?_
    apply prod_congr rfl
    intro p h
    have h1 := (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hd
      (Nat.dvd_of_mem_primeFactors h)
    rw [← pow_succ, Nat.sub_add_cancel h1]
  rw [he, Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  refine prod_congr rfl fun p _ => ?_
  rw [Nat.cast_pow, mul_comm (-σ), Real.rpow_natCast_mul (Nat.cast_nonneg _)]

theorem b_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : m.Coprime n) (σ : ℝ) :
    b σ (m*n) = b σ m * b σ n := by
  simp only [b_radical (mul_ne_zero hm hn) σ, b_radical hm σ, b_radical hn σ]
  rw [Nat.primeFactors_mul hm hn, prod_union hc.disjoint_primeFactors,
    ← Nat.div_mul_div_comm (Nat.prod_primeFactors_dvd m) (Nat.prod_primeFactors_dvd n),
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem b_divisor {ι : Type*} [Fintype ι] {P : ι → ℕ} (hp : ∀ i, (P i).Prime)
    (hinj : Function.Injective P) (σ : ℝ) (K : ℕ) (j : ι → Fin (K+1)) :
    b σ (CompleteProduct.divisor P K j) = ∏ i, b σ (P i ^ (j i).val) := by
  classical
  suffices ∀ t : Finset ι, b σ (∏ i ∈ t, P i ^ (j i).val) =
      ∏ i ∈ t, b σ (P i ^ (j i).val) from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi, prod_insert hi, b_mul (pow_ne_zero _ (hp i).ne_zero)
      (prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (hp l).ne_zero)) _ σ, ih]
    refine Nat.Coprime.prod_right fun l hl => Nat.Coprime.pow _ _ ?_
    exact (Nat.coprime_primes (hp i) (hp l)).mpr (fun he => hi (hinj he ▸ hl))

theorem weight_one {V : ℕ} (hV : 0 < V) (σ : ℝ) :
    (∑ v ∈ Icc 1 V, weight V σ v) = 1 :=
  divisorWeight_one hV (b_one σ)

theorem weight_bound {V v : ℕ} (hv : 0 < v) {σ : ℝ} (hσ : 0 ≤ σ) :
    |weight V σ v| ≤ (V:ℝ) / v :=
  divisorWeight_bound _ hv (fun d _ => ⟨b_nonneg σ d, b_le_one hσ d⟩)

end Intersective.Paired
