import Intersective.PairedRowFamily
import Intersective.PairedGlobal

/-! # Section 7. The common difference and the number of ordered choices -/
noncomputable section
open Finset Polynomial
namespace Intersective.Paired

variable {h : ℤ[X]} {F : Family} {B : Finset ℕ} {X₀ k v : ℕ}

/-- Both common differences are divisible by v, since this holds for
every possible first row and local orders can be reversed. -/
theorem dvd_step (g : Growth k F) (hv : 0 < v) (i : RowChoice F v) :
    v ∣ step i := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hv.ne']
  apply prod_dvd_prod_of_dvd
  intro p hp
  exact pow_dvd_pow p (g.lower p (Nat.prime_of_mem_primeFactors hp) _ _)

theorem depth_positive {p : ℕ} (hp : p ∈ v.primeFactors) : 0 < v.factorization p :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

namespace RowPairs
variable (R : RowPairs h F B X₀)
include R

theorem card_product (v : ℕ) :
    Fintype.card (RowChoice F v) =
      ∏ p ∈ v.primeFactors, columnCount h B X₀ p (v.factorization p) := by
  unfold RowChoice
  rw [Fintype.card_pi, ← prod_coe_sort v.primeFactors]
  apply prod_congr rfl
  intro p _
  let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  exact (R.ordered p.val _ (depth_positive p.property)).2

/-- The first product counts the perturbed pairs and the second counts
the points of Cₚ. Bad primes have only one possible pair. -/
theorem card (v : ℕ) :
    Fintype.card (RowChoice F v) =
      (∏ p ∈ v.primeFactors with p ∉ B ∧ (2 ≤ v.factorization p ∨ p ≤ X₀), 2 * (p-1)) *
      ∏ p ∈ v.primeFactors with X₀ < p ∧ v.factorization p = 1, curveCount h p := by
  rw [R.card_product,prod_filter,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hx := depth_positive hp
  by_cases hb : p ∈ B
  · simp [columnCount,hb,(R.small p hb).not_gt]
  by_cases hd : X₀ < p ∧ v.factorization p = 1
  · simp [columnCount,hb,hd.1,hd.2,hd.1.not_ge]
  · have hu : 2 ≤ v.factorization p ∨ p ≤ X₀ := by omega
    simp [columnCount,hb,hd,hu]

/-- When each p ∣ v exceeds X₀ and νₚ(v) ≥ 2, the count is 2^ω(v) φ(rad(v)). -/
theorem card_case_three (hv : ∀ p ∈ v.primeFactors, X₀ < p ∧ 2 ≤ v.factorization p) :
    Fintype.card (RowChoice F v) =
      2 ^ v.primeFactors.card * Nat.totient (∏ p ∈ v.primeFactors, p) := by
  let d := ∏ p ∈ v.primeFactors, p
  have hd : Squarefree d := Nat.squarefree_prod_primeFactors v
  have hprime : d.primeFactors = v.primeFactors :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hφ : Nat.totient d = ∏ p ∈ v.primeFactors, (p-1) := by
    rw [Nat.totient_eq_prod_factorization hd.ne_zero,← hprime]
    change (∏ p ∈ d.primeFactors, p ^ (d.factorization p - 1) * (p-1)) = _
    refine prod_congr rfl fun p _ => ?_
    rw [Nat.sub_eq_zero_of_le ((Nat.squarefree_iff_factorization_le_one hd.ne_zero).mp hd p),
      pow_zero, one_mul]
  rw [R.card_product,hφ,← prod_const,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hl,he⟩ := hv p hp
  have hb : p ∉ B := fun hh => hl.not_ge (R.small _ hh)
  simp [columnCount,hb,show v.factorization p ≠ 1 by omega]

end RowPairs
end Intersective.Paired
