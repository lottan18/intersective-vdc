import Intersective.PrimeCRTSquarefree

/-! # The average over the pairs (1+t,1−t)

The weight is zero at any inadmissible pair. Thus it is convenient to
sum over the whole residue ring. Each member of a pair has factor 1/2.
-/

noncomputable section
open Finset
namespace Intersective.Shifted

variable {v : ℕ}

def pairWeight (v : ℕ) (t : ZMod v) : ℝ :=
  ∏ s ∈ v.primeFactors, w s (ZMod.cast t)

theorem pairWeight_nonneg (t : ZMod v) : 0 ≤ pairWeight v t :=
  prod_nonneg fun _ _ => w_nonneg _ _

theorem pairWeight_even (t : ZMod v) : pairWeight v (-t) = pairWeight v t := by
  refine prod_congr rfl fun s hs => ?_
  rw [ZMod.cast_neg (Nat.mem_primeFactors.mp hs).2.1, w_neg]

theorem pairWeight_sum [NeZero v] (hv : Squarefree v) :
    ∑ t : ZMod v, pairWeight v t = 1 := by
  classical
  let : ∀ i : ↥v.primeFactors, NeZero i.val :=
    fun i => ⟨(Nat.prime_of_mem_primeFactors i.property).ne_zero⟩
  trans ∏ i : ↥v.primeFactors, ∑ t : ZMod i.val, w i.val t
  · rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (crt hv).toEquiv _ _ fun t => ?_
    rw [pairWeight, ← prod_coe_sort]
    refine prod_congr rfl fun i _ => ?_
    change w i.val (ZMod.cast t) = w i.val (crt hv t i)
    rw [crt_apply]
  · refine prod_eq_one fun i _ => ?_
    let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    exact w_sum

theorem pairWeight_admissible (hv : Squarefree v) (t : ZMod v)
    (ht : pairWeight v t ≠ 0) : IsUnit (1+t) ∧ IsUnit (1-t) := by
  have hl (i : ↥v.primeFactors) : IsUnit (1 + crt hv t i) ∧ IsUnit (1 - crt hv t i) := by
    let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    rw [crt_apply]
    have h : w i.val (ZMod.cast t) ≠ 0 :=
      fun e => ht (prod_eq_zero i.property e)
    constructor
    · rw [isUnit_iff_ne_zero]
      intro e
      have he : (ZMod.cast t : ZMod i.val) = -1 := eq_neg_of_add_eq_zero_right e
      exact h (he ▸ w_neg_one)
    · rw [isUnit_iff_ne_zero]
      intro e
      apply h
      rw [← sub_eq_zero.mp e, w_one]
  constructor
  · apply IsUnit.of_map (crt hv)
    rw [Pi.isUnit_iff, map_add, map_one]
    exact fun i => (hl i).1
  · apply IsUnit.of_map (crt hv)
    rw [Pi.isUnit_iff, map_sub, map_one]
    exact fun i => (hl i).2

theorem totient_pairWeight (hv : Squarefree v) (t : ZMod v) :
    (v.totient:ℝ) * pairWeight v t = ∏ p ∈ v.primeFactors, Umod p (ZMod.cast t) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hv,
    Nat.div_self (Nat.pos_of_ne_zero hv.ne_zero), one_mul, Nat.cast_prod, pairWeight,
    ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one, Umod]

def pairAverage (v : ℕ) [NeZero v] (A : ZMod v → ℂ) : ℂ :=
  ∑ t : ZMod v, (pairWeight v t : ℂ) *
    ((v.totient : ℂ)/2 * A (1+t) + (v.totient : ℂ)/2 * A (1-t))

theorem pairAverage_first [NeZero v] (A : ZMod v → ℂ) :
    pairAverage v A = ∑ t : ZMod v, (v.totient:ℂ) * pairWeight v t * A (1+t) := by
  have he : (∑ t : ZMod v, (pairWeight v t:ℂ) * (v.totient/2 * A (1-t))) =
      ∑ t : ZMod v, (pairWeight v t:ℂ) * (v.totient/2 * A (1+t)) := by
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun t => ?_
    simp [pairWeight_even,sub_eq_add_neg]
  unfold pairAverage
  simp_rw [mul_add]
  rw [sum_add_distrib, he, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem pair_pick [NeZero v] (hv : Squarefree v) (y : ZMod v) (c : ℂ) :
    pairAverage v (fun r => if y = r then c else 0) =
      (∏ p ∈ v.primeFactors, (Umod p (ZMod.cast (y-1)) : ℂ)) * c := by
  rw [pairAverage_first, ← Complex.ofReal_prod, ← totient_pairWeight hv, Complex.ofReal_mul]
  rw [sum_eq_single (y-1)]
  · simp
  · intro t _ ht
    have he : y ≠ 1 + t := by intro h; apply ht; rw [h]; abel
    simp [he]
  · simp

theorem pairAverage_sum {ι : Type*} [NeZero v] (s : Finset ι) (A : ι → ZMod v → ℂ) :
    pairAverage v (fun r => ∑ i ∈ s, A i r) = ∑ i ∈ s, pairAverage v (A i) := by
  simp_rw [pairAverage_first, mul_sum]
  rw [sum_comm]

end Intersective.Shifted
