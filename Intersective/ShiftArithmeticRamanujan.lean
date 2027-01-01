import TauCeti.NumberTheory.CircleMethod.RamanujanSum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Ramanujan identity at a shifted prime

The term with p dividing q is handled separately, and all these terms
together cost at most q times the largest coefficient.
-/

noncomputable section
open Finset ArithmeticFunction TauCeti
open scoped ArithmeticFunction.Moebius
namespace Intersective.Shifted

/-- For squarefree q, μ(q)c_q(p) equals 1 off the prime divisors of q
and 1−p on them. -/
theorem shift_ramanujan_identity {q p : ℕ} (hq : Squarefree q) (hp : p.Prime) :
    (μ q : ℂ) * ramanujanSum q p + (if p ∣ q then (p:ℂ) else 0) = 1 := by
  have hm : (μ q : ℂ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hq
  by_cases hd : p ∣ q
  · obtain ⟨m, rfl⟩ := hd
    have hpm := Nat.coprime_of_squarefree_mul hq
    have hg : Int.gcd (p:ℤ) (m:ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hpm
    have hm' : (μ m : ℂ) = -(μ (p*m) : ℂ) := by
      rw [isMultiplicative_moebius.map_mul_of_coprime hpm, moebius_apply_prime hp]
      push_cast
      ring
    rw [ite_eq_left (dvd_mul_right p m), ramanujanSum_mul hpm, ramanujanSum_prime hp,
      ite_eq_left (dvd_refl _), ramanujanSum_of_gcd_eq_one hg, hm']
    linear_combination (1 - (p:ℂ)) * hm
  · have hg : Int.gcd (p:ℤ) (q:ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hp.coprime_iff_not_dvd.mpr hd
    rw [ite_eq_right hd, add_zero, ramanujanSum_of_gcd_eq_one hg, ← sq, hm]

private theorem sum_le_product (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∑ p ∈ s, p ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    have hpt : 2 ≤ p := hs p (mem_insert_self _ _)
    have ht : ∀ m ∈ t, 2 ≤ m := fun m hm => hs m (mem_insert_of_mem hm)
    rw [sum_insert hp, prod_insert hp]
    rcases t.eq_empty_or_nonempty with he | ⟨m, hm⟩
    · simp [he]
    have ht2 : 2 ≤ ∑ j ∈ t, j :=
      (ht m hm).trans (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm)
    have hprod := ih ht
    have hmul := Nat.mul_le_mul_left p hprod
    nlinarith only [hmul, hpt, ht2]

theorem shift_divisor_sum {q : ℕ} (hq : Squarefree q)
    (s : Finset ℕ) (hs : ∀ n ∈ s, (n+1).Prime) :
    (∑ n ∈ s with n+1 ∣ q, (n+1)) ≤ q := by
  let t := (s.filter fun n => n+1 ∣ q).image Nat.succ
  have ht : t ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    exact Nat.mem_primeFactors.mpr ⟨hs n hn, hd, hq.ne_zero⟩
  calc
    _ = ∑ p ∈ t, p := by
      unfold t
      rw [sum_image Nat.succ_injective.injOn]
    _ ≤ ∑ p ∈ q.primeFactors, p := sum_le_sum_of_subset ht
    _ ≤ ∏ p ∈ q.primeFactors, p :=
      sum_le_product _ (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = q := Nat.prod_primeFactors_of_squarefree hq

theorem shift_error_bound {q : ℕ} (hq : Squarefree q) (s : Finset ℕ)
    (a : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hs : ∀ n ∈ s, (n+1).Prime)
    (ha : ∀ n ∈ s, |a n| ≤ B) :
    ‖∑ n ∈ s with n+1 ∣ q, (a n:ℂ) * ((n+1:ℕ):ℂ)‖ ≤ (q:ℝ) * B := by
  calc
    _ ≤ ∑ n ∈ s with n+1 ∣ q, ((n+1:ℕ):ℝ) * B := by
      apply norm_sum_le_of_le
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_left (ha n (mem_filter.mp hn).1) (Nat.cast_nonneg _)
    _ ≤ (q:ℝ) * B := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast shift_divisor_sum hq s hs) hB

end Intersective.Shifted
