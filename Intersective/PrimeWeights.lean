import Intersective.DivisorWeights
import Intersective.PrimeCRTDefs

/-!
# Section 10.1. Divisor weights and exact cancellation

The coefficients are signed. The same coefficient system acts on every
squarefree denominator. The local functions below can also be applied to
the weight at an individual prime in the smoothed exponential sum.
-/

noncomputable section
open Finset ArithmeticFunction
namespace Intersective.Shifted

def b (d : ℕ) : ℝ := if Squarefree d then 1 else 0

theorem b_eq (d : ℕ) : b d = (moebius d : ℝ)^2 := by
  rw [← Int.cast_pow, moebius_sq]
  simp [b, apply_ite]

def weight (V : ℕ) : ℕ → ℝ := divisorWeight V b

theorem weight_sum {V : ℕ} (hV : 0 < V) :
    ∑ v ∈ Icc 1 V, weight V v = 1 := by
  exact divisorWeight_one hV (by simp [b])

theorem weight_bound (V : ℕ) {v : ℕ} (hv : 0 < v) :
    |weight V v| ≤ (V:ℝ) / v := by
  exact divisorWeight_bound V hv (by intro n _; unfold b; split <;> norm_num)

theorem weight_zero (V : ℕ) {v : ℕ} (hv : ¬Squarefree v) : weight V v = 0 := by
  unfold weight divisorWeight
  refine sum_eq_zero fun n hn => ?_
  have h : ¬ Squarefree n := fun h => hv (h.squarefree_of_dvd (mem_filter.mp hn).2)
  simp [b, h]

/-- For any coefficients supported on squarefree indices, the total on
the multiples of a higher prime power vanishes term by term. -/
theorem forced_zero {s j : ℕ} (hs : s.Prime) (hj : 2 ≤ j) (V : ℕ)
    (c : ℕ → ℝ) (hc : ∀ n, ¬ Squarefree n → c n = 0) :
    ∑ v ∈ Icc 1 V with s^j ∣ v, c v = 0 := by
  refine sum_eq_zero fun v hv => hc v ?_
  intro h
  apply Nat.squarefree_iff_prime_squarefree.mp h s hs
  rw [← pow_two]
  exact dvd_trans (pow_dvd_pow _ hj) (mem_filter.mp hv).2

theorem weight_multiples {d : ℕ} (hd : Squarefree d) (V : ℕ) :
    ∑ v ∈ Icc 1 V with d ∣ v, weight V v = if d ≤ V then 1 else 0 := by
  split_ifs with h
  · rw [weight, divisorWeight_sum V b (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd.ne_zero,h⟩)]
    simp [b, hd]
  · refine sum_eq_zero fun v hv => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp h₁
    exact (h ((Nat.le_of_dvd h₃ h₂).trans h₄)).elim

theorem weight_formula {v : ℕ} (hv : 0 < v) (V : ℕ) :
    weight V v = b v * ∑ j ∈ Icc 1 (V/v) with j.Coprime v, (moebius j:ℝ) := by
  by_cases hs : Squarefree v
  · rw [weight, divisorWeight_formula _ _ hv, show b v = 1 by simp [b,hs],
      one_mul, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : Squarefree j
    · have e : Squarefree (v*j) ↔ j.Coprime v := by
        rw [Nat.coprime_comm]
        exact ⟨Nat.coprime_of_squarefree_mul, fun hc => (Nat.squarefree_mul hc).mpr ⟨hs,hj⟩⟩
      simp [b, e]
    · simp [moebius_eq_zero_of_not_squarefree hj]
  · simp [weight_zero V hs, b, hs]

theorem subset_product_dvd {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) {v : ℕ}
    (hv : 0 < v) : (∀ p ∈ P, p ∣ v) ↔ (∏ p ∈ P, p) ∣ v := by
  have e := Nat.prod_primeFactors_dvd_iff (n := ∏ p ∈ P, p) hv.ne'
  rw [Nat.primeFactors_prod hp] at e
  rw [e]
  exact ⟨fun h p h₁ => Nat.mem_primeFactors.mpr ⟨hp p h₁, h p h₁, hv.ne'⟩,
    fun h p h₁ => (Nat.mem_primeFactors.mp (h h₁)).2.1⟩

/-- The product expansion with its exact cutoff. The unprimed factor is
used away from v and the primed factor at primes dividing v. -/
theorem expand {q : ℕ} (hs : Squarefree q) (V : ℕ) (f g : ℕ → ℂ) :
    (∑ v ∈ Icc 1 V, (weight V v : ℂ) *
      ∏ p ∈ q.primeFactors, if p ∣ v then g p else f p) =
    ∑ P ∈ q.primeFactors.powerset, if (∏ p ∈ P, p) ≤ V then
      (∏ p ∈ P, (g p - f p)) * ∏ p ∈ q.primeFactors \ P, f p else 0 := by
  have e (v p : ℕ) : (if p ∣ v then g p else f p) =
      (if p ∣ v then g p - f p else 0) + f p := by split <;> simp
  simp_rw [e, prod_add, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P hP => ?_
  have hp : ∀ p ∈ P, Nat.Prime p :=
    fun p h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hP h)
  have hd : (∏ p ∈ P, p) ∣ q :=
    (prod_dvd_prod_of_subset P _ id (mem_powerset.mp hP)).trans (Nat.prod_primeFactors_dvd q)
  have hm := weight_multiples (hs.squarefree_of_dvd hd) V
  let K := (∏ p ∈ P, (g p - f p)) * ∏ p ∈ q.primeFactors \ P, f p
  trans (↑(∑ v ∈ Icc 1 V with (∏ p ∈ P, p) ∣ v, weight V v) : ℂ) * K
  · rw [Complex.ofReal_sum, sum_mul, sum_filter]
    refine sum_congr rfl fun v hv => ?_
    simp only [prod_ite_zero, subset_product_dvd hp (mem_Icc.mp hv).1]
    simp [K, ite_mul, mul_ite]
  · rw [hm]
    split <;> simp [K]

theorem expand_small {q V : ℕ} (hs : Squarefree q) (hV : q ≤ V) (f g : ℕ → ℂ) :
    (∑ v ∈ Icc 1 V, (weight V v : ℂ) *
      ∏ p ∈ q.primeFactors, if p ∣ v then g p else f p) =
    ∏ p ∈ q.primeFactors, g p := by
  rw [expand hs]
  have e : (∏ p ∈ q.primeFactors, g p) =
      ∏ p ∈ q.primeFactors, ((g p - f p) + f p) := by simp
  rw [e, prod_add]
  refine sum_congr rfl fun P hP => ite_eq_left ?_
  have hd : (∏ p ∈ P, p) ∣ q :=
    (prod_dvd_prod_of_subset P _ id (mem_powerset.mp hP)).trans (Nat.prod_primeFactors_dvd q)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd).trans hV

end Intersective.Shifted
