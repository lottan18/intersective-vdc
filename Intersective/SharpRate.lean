import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Decay on a finite family of prime-power grids -/

noncomputable section
open Finset
namespace Intersective.Sharp

/-- At each level where the frequency is still divisible by the next
power of the prime, the rate of the remaining levels is halved. -/
def rate (p : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | m+1, j, n => if p^(j+1) ∣ n then rate p m (j+1) n / 2 else 1

@[simp] theorem rate_zero (p m j : ℕ) : rate p m j 0 = 0 := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp [rate, ih]

theorem rate_nonneg (p m j n : ℕ) : 0 ≤ rate p m j n := by
  induction m generalizing j with
  | zero => exact le_rfl
  | succ m ih =>
    rw [rate]
    split
    · exact div_nonneg (ih _) zero_le_two
    · exact zero_le_one

private theorem rate_at_prime {p m j n : ℕ} (hm : 1 ≤ m) (hd : ¬ p^(j+m) ∣ n) :
    1 / (2:ℝ)^m ≤ rate p m j n := by
  induction m, hm using Nat.le_induction generalizing j with
  | base =>
    rw [rate, ite_eq_right hd]
    exact div_le_self zero_le_one (one_le_pow₀ one_le_two)
  | succ m hm ih =>
    rw [rate]
    split
    · rw [pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right
        (ih (j := j+1) (by rwa [show j+1+m = j+(m+1) by omega])) zero_le_two
    · exact div_le_self zero_le_one (one_le_pow₀ one_le_two)

/-- There is a prime whose first `m` powers do not all divide `n`.
That prime already supplies the required lower bound for the total rate. -/
theorem rate_bound {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) {m n : ℕ}
    (hn : 0 < n) (hl : n < (∏ p ∈ P, p) ^ m) :
    1 / (2:ℝ)^m ≤ ∑ p ∈ P, rate p m 1 n := by
  have hm : 1 ≤ m := by
    by_contra! h
    rw [show m = 0 by omega, pow_zero] at hl
    omega
  have h : ∃ p ∈ P, ¬ p^m ∣ n := by
    by_contra! h
    apply hl.not_ge
    apply Nat.le_of_dvd hn
    rw [← prod_pow]
    refine prod_dvd_of_isRelPrime (fun p h₁ q h₂ hpq => ?_) h
    exact Nat.coprime_iff_isRelPrime.mp
      ((((Nat.coprime_primes (hp p h₁) (hp q h₂)).mpr hpq).pow_left m).pow_right m)
  obtain ⟨p, hmP, hd⟩ := h
  exact (rate_at_prime hm (fun hd' => hd ((pow_dvd_pow p (Nat.le_add_left m 1)).trans hd'))).trans
    (single_le_sum (f := fun p => rate p m 1 n) (fun _ _ => rate_nonneg _ _ _ _) hmP)

end Intersective.Sharp
