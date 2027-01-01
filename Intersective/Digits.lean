import Intersective.LocalGeneral

/-! The first nonzero p-adic digit and its normalization by (Q/p)^j. -/
open Polynomial Finset
namespace Intersective

/-- First nonzero digits of values of h divisible by p. -/
def firstDigits (h : ℤ[X]) (p : ℕ) : Set (ZMod p) :=
  {u | u ≠ 0 ∧ ∃ (b : ℤ) (j : ℕ) (m : ℤ), 1 ≤ j ∧
    h.eval b = (p : ℤ)^j * m ∧ (m : ZMod p) = u}

/-- Dividing the prime product Q by p leaves a unit modulo p. -/
theorem prod_unit (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (p : ℕ) (hm : p ∈ P) :
    ¬ p ∣ (∏ q ∈ P, q) / p := by
  rw [← P.prod_erase_mul (fun q => q) hm, Nat.mul_div_cancel _ (hp p hm).pos,
    (Nat.prime_iff.mp (hp p hm)).dvd_finsetProd_iff]
  rintro ⟨q,hq,hd⟩
  obtain ⟨hne,hmem⟩ := mem_erase.mp hq
  exact hne ((Nat.prime_dvd_prime_iff_eq (hp p hm) (hp q hmem)).mp hd).symm

/-- If h(b) = Q^j n and p does not divide n, its first nonzero digit
is (Q/p)^j n modulo p. Hence the normalized sign at n is +1. -/
theorem digit_sign {R p Q j : ℕ} [Fact p.Prime] (h : ℤ[X]) (hp : p ∣ Q)
    (hunit : ¬ p ∣ Q / p) (hj : 1 ≤ j)
    (ha : ∀ v ∈ firstDigits h p, -v ∉ firstDigits h p)
    (hb : ∀ b : ZMod p, b ≠ 0 → ∀ v, b ^ R * v ∈ firstDigits h p ↔ v ∈ firstDigits h p) :
    ∃ D : DigitSign p R, ∀ n : ℤ, (∃ b : ℤ, h.eval b = (Q : ℤ)^j * n) →
      (n : ZMod p) ≠ 0 → D.φ (n : ZMod p) = 1 := by
  let c : ZMod p := ((Q / p : ℕ) : ZMod p)^j
  have hc : c ≠ 0 := pow_ne_zero j (mt (ZMod.natCast_eq_zero_iff (Q / p) p).mp hunit)
  refine ⟨DigitSign.ofDigits (firstDigits h p) c ha hb, ?_⟩
  rintro n ⟨b,he⟩ hn
  apply DigitSign.ofDigits_one
  refine ⟨mul_ne_zero hc hn, b, j, ((Q / p : ℕ) : ℤ)^j * n, hj, ?_, ?_⟩
  · have hQ : (p : ℤ) * ((Q / p : ℕ) : ℤ) = Q := by exact_mod_cast Nat.mul_div_cancel' hp
    rw [he, ← mul_assoc, ← mul_pow, hQ]
  · simp only [c, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

end Intersective
