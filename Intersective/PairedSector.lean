import Intersective.PairedError
import Intersective.SectorProduct

/-! # Section 7. Only bad primes contribute to the argument

The factor z is always computed with the same truncation index K.
The local positivity and disk estimates may use a smaller J.
-/
noncomputable section
open Polynomial Finset Real
namespace Intersective.Paired

private theorem radius {k A σ : ℝ} {p : ℕ} {B : Finset ℕ}
    (hA : 0 ≤ A) (hs : 0 ≤ σ) (hb : p ∈ B)
    (hsmall : A * σ * badSum B k σ ≤ 1/2) :
    A * σ * log p * (p:ℝ)^(σ - 1/k) ≤ 1/2 := by
  rw [mul_assoc (A*σ)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA hs)) hsmall
  exact single_le_sum (f := fun p : ℕ => log p * (p:ℝ)^(σ - 1/k))
    (fun p _ => mul_nonneg (log_natCast_nonneg p) (by positivity)) hb

/-- Sum the angle estimates as in (7.6)–(7.8), keeping the factor π/2 explicit. -/
theorem sector {q : ℕ} (Z : q.primeFactors → ℂ) {B : Finset ℕ}
    {k A σ : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ σ)
    (hsmall : A * σ * badSum B k σ ≤ 1/2)
    (hgood : ∀ p : q.primeFactors, p.val ∉ B → ∃ t : ℝ, 0 < t ∧ Z p = t)
    (hbad : ∀ p : q.primeFactors, p.val ∈ B → |(Z p).arg| ≤
      π/2 * (A * σ * log p.val * (p.val:ℝ)^(σ - 1/k))) :
    (∏ p, Z p) ∈ quarterSector := by
  apply product_in_quarter
  let w (p : ℕ) := log p * (p:ℝ)^(σ - 1/k)
  have hprime (p : q.primeFactors) :
      |(Z p).arg| ≤ π/2 * (A*σ * (if p.val ∈ B then w p.val else 0)) := by
    split
    · rename_i hp
      simpa only [w, mul_assoc] using hbad p hp
    · rename_i hp
      obtain ⟨t,ht,he⟩ := hgood p hp
      simp [he, Complex.arg_ofReal_of_nonneg ht.le]
  refine (sum_le_sum fun p _ => hprime p).trans ?_
  rw [← mul_sum, ← mul_sum]
  have hsum : (∑ p : q.primeFactors, if p.val ∈ B then w p.val else 0) ≤ badSum B k σ := by
    rw [sum_coe_sort q.primeFactors (fun p => if p ∈ B then w p else 0), ← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
      (fun p _ _ => mul_nonneg (log_natCast_nonneg p) (by positivity))
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hsum (mul_nonneg hA hs)).trans hsmall)
    (by positivity : 0 ≤ π/2)).trans_eq (by ring)

theorem complete_sector {h : ℤ[X]} {F : Family} {B : Finset ℕ}
    {A σ : ℝ} (hk : 2 ≤ h.natDegree) (hA : 0 ≤ A) (loc : LocalEstimates h F B A)
    (hs : 0 ≤ σ) (hu : σ ≤ 1/(4*(h.natDegree:ℝ)))
    (hsmall : quasiA h.natDegree A * σ * badSum B h.natDegree σ ≤ 1/2)
    {q K : ℕ} (hK : q ≤ K) (a : q.primeFactors → ℕ)
    (hc : ∀ p, (a p).Coprime (p.val^q.factorization p.val))
    (R : q.primeFactors → ℕ → ℂ)
    (hr : ∀ p : q.primeFactors, letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
                               R p = S h F p.val (a p) (q.factorization p.val)) :
    (∏ i, ∑ j : Fin (K+1), CompleteProduct.localTerm Subtype.val R (b σ) K i j) ∈
      quarterSector := by
  have hA' := quasiA_nonneg (by exact_mod_cast hk : 2 ≤ (h.natDegree:ℝ)) hA
  have hm (p : q.primeFactors) : 0 < q.factorization p.val ∧ q.factorization p.val < K := by
    obtain ⟨hp,hd,hq⟩ := Nat.mem_primeFactors.mp p.property
    exact ⟨hp.factorization_pos_of_dvd hq hd, (Nat.factorization_lt _ hq).trans_le hK⟩
  apply sector _ hA' hs hsmall
  · intro p hb
    have hp := Nat.prime_of_mem_primeFactors p.property
    let : Fact p.val.Prime := ⟨hp⟩
    obtain ⟨J,hJ,hst,ht⟩ := good_star hk hp (loc.good _ _ _ (hm p).1 (hc p) hb)
      (norm_S _ _ _ _ _) hs hu
    rw [local_sum Subtype.val R p hp (by have := (hm p).2; omega : J+1 ≤ K)
      (m := q.factorization p.val) (by rw [hr p]; exact hst), hr p]
    exact ht
  · intro p hb
    have hp := Nat.prime_of_mem_primeFactors p.property
    let : Fact p.val.Prime := ⟨hp⟩
    obtain ⟨J,hJ,H⟩ := loc.bad _ _ _ (hm p).1 (hc p) hb
    rw [local_sum Subtype.val R p hp (by have := (hm p).2; omega : J+1 ≤ K)
      (m := q.factorization p.val) (by rw [hr p]; exact H.stable), hr p]
    exact H.bad_angle hs hu (radius hA' hs hb hsmall)

end Intersective.Paired
