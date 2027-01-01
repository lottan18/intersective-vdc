import Intersective.QuasiCNNewton
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Pi

/-! # The 2k-th moment over all coefficients modulo a prime

We expand the k-th power, then use orthogonality in the coefficients
to count pairs of tuples with the same first k power sums.
-/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Intersective.CN

variable {k p : ℕ} [Fact p.Prime]

/-- Complete sum with the k nonconstant coefficients specified. -/
def primeSum (a : Fin k → ZMod p) : ℂ :=
  ∑ x : ZMod p, ZMod.stdAddChar (∑ j, a j * x ^ (j.val + 1))

private theorem char_sum {ι : Type*} (s : Finset ι) (x : ι → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, x i) = ∏ i ∈ s, ZMod.stdAddChar (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem primeSum_pow (a : Fin k → ZMod p) :
    primeSum a ^ k = ∑ x : Fin k → ZMod p, ZMod.stdAddChar (∑ j, a j * powers x j) := by
  have h := Fintype.prod_sum (fun (_ : Fin k) (z : ZMod p) =>
    ZMod.stdAddChar (∑ j, a j * z ^ (j.val + 1)))
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  rw [primeSum, h]
  refine sum_congr rfl fun x _ => ?_
  rw [← char_sum, sum_comm]
  simp only [powers, mul_sum]

private theorem orthogonality (x y : Fin k → ZMod p) :
    (∑ a : Fin k → ZMod p, ZMod.stdAddChar (∑ j, a j * (x j - y j))) =
      if x = y then (p:ℂ)^k else 0 := by
  split_ifs with h
  · subst h
    simp
  let ψ : AddChar (Fin k → ZMod p) ℂ :=
    ⟨fun a => ZMod.stdAddChar (∑ j, a j * (x j - y j)), by simp, by
      intro a b
      simp only [Pi.add_apply, add_mul, sum_add_distrib, AddChar.map_add_eq_mul]⟩
  suffices hψ : ψ ≠ 1 from AddChar.sum_eq_zero_of_ne_one hψ
  intro heq
  apply h
  ext j
  have hj : ZMod.stdAddChar (∑ i, Pi.single j (1 : ZMod p) i * (x i - y i)) =
      ZMod.stdAddChar (0 : ZMod p) := by
    change ψ _ = _
    rw [heq]
    simp
  apply sub_eq_zero.mp
  simpa only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    using ZMod.injective_stdAddChar hj

private theorem moment_identity :
    (∑ a : Fin k → ZMod p, ‖primeSum a‖^(2*k)) =
      ∑ x : Fin k → ZMod p, (#{y : Fin k → ZMod p | powers x = powers y} : ℝ) * (p:ℝ)^k := by
  apply Complex.ofReal_inj.mp
  have h (a : Fin k → ZMod p) : (↑(‖primeSum a‖^(2*k)) : ℂ) =
      ∑ x : Fin k → ZMod p, ∑ y : Fin k → ZMod p,
        ZMod.stdAddChar (∑ j, a j * (powers x j - powers y j)) := by
    rw [Complex.ofReal_pow, mul_comm 2 k, pow_mul, ← Complex.ofReal_pow, ← norm_pow,
      ← Complex.mul_conj', primeSum_pow, map_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, mul_sub,
      sum_sub_distrib]
    rw [sub_eq_add_neg]
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [orthogonality]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  push_cast
  rfl

theorem primeSum_moment_le (hk : k < p) :
    (∑ a : Fin k → ZMod p, ‖primeSum a‖^(2*k)) ≤ (k:ℝ)^k * (p:ℝ)^(2*k) := by
  rw [moment_identity]
  calc
    _ ≤ ∑ _x : Fin k → ZMod p, (k:ℝ)^k * (p:ℝ)^k := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast card_powers_eq_le hk x
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, two_mul, pow_add]
      ring

end Intersective.CN
