import Intersective.Walk

/-! # The late-time estimate for the iterated lower bound on the grid modulo Q

The real part of the grid Fourier coefficient suffices, since both the
cosine sum and the multiplier exp(-M(r)s) are even.
-/
noncomputable section
open Finset Squares.LowerAnalytic
namespace Intersective

variable {Q : ℕ} [NeZero Q]

private def gridCos (r x : ZMod Q) : ℝ := (ZMod.stdAddChar (x * r)).re

private theorem gridCos_orth (r : ZMod Q) :
    ∑ x : ZMod Q, gridCos r x = if r = 0 then (Q : ℝ) else 0 := by
  unfold gridCos
  rw [← Complex.re_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q), ZMod.card]
  split <;> simp

private theorem gridCos_mul (n r x : ZMod Q) :
    2 * (gridCos n x * gridCos r x) = gridCos (n - r) x + gridCos (n + r) x := by
  have hc (u : ZMod Q) :
      ZMod.stdAddChar (-u) = starRingEnd ℂ (ZMod.stdAddChar u) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj]
  simp only [gridCos, sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul, hc,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The real part of the grid Fourier coefficient at r. -/
def gridCoeff (f : ZMod Q → ℝ) (r : ZMod Q) : ℝ :=
  (∑ x : ZMod Q, f x * gridCos r x) / Q

theorem gridCoeff_zero (f : ZMod Q → ℝ) :
    gridCoeff f 0 = (∑ x : ZMod Q, f x) / Q := by
  simp [gridCoeff, gridCos, AddChar.map_zero_eq_one]

theorem gridCoeff_bound (f : ZMod Q → ℝ) (hf : ∀ x, 0 ≤ f x) (r : ZMod Q) :
    |gridCoeff f r| ≤ gridCoeff f 0 := by
  rw [gridCoeff_zero, gridCoeff, abs_div, abs_of_nonneg (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (hf x)]
  apply mul_le_of_le_one_right (hf x)
  unfold gridCos
  refine (Complex.abs_re_le_norm _).trans ?_
  exact (Circle.norm_coe (ZMod.toCircle (x * r))).le

private theorem gridCoeff_cos (n r : ZMod Q) :
    2 * gridCoeff (gridCos n) r =
      (if n = r then 1 else 0) + (if -n = r then 1 else 0) := by
  have h : n + r = 0 ↔ -n = r := add_eq_zero_iff_neg_eq
  rw [gridCoeff, ← mul_div_assoc, mul_sum]
  simp only [gridCos_mul, sum_add_distrib, gridCos_orth, sub_eq_zero, h]
  have hQ : (Q : ℝ) ≠ 0 := NeZero.ne _
  split_ifs <;> field_simp <;> ring

private theorem grid_cos_inversion (d : ZMod Q → ℝ) (he : ∀ n, d (-n) = d n) (n : ZMod Q) :
    ∑ r : ZMod Q, d r * gridCoeff (gridCos n) r = d n := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [mul_sum]
  simp only [mul_left_comm 2 (d _), gridCoeff_cos, mul_add, mul_ite, mul_one, mul_zero,
    sum_add_distrib, sum_ite_eq, mem_univ, ite_true, he]
  rw [two_mul]

private theorem grid_eval (S : Finset ℕ) (a : ℕ → ℝ) (a₀ : ℝ) (x : ZMod Q) :
    cosineSum S id a a₀ (x.val / (Q : ℝ)) =
      a₀ * gridCos 0 x + ∑ n ∈ S, a n * gridCos (n : ZMod Q) x := by
  have h (n : ℕ) : gridCos (n : ZMod Q) x =
      Real.cos (2 * Real.pi * (n : ℝ) * (x.val / (Q : ℝ))) := by
    rw [gridCos, mul_comm, ← wave_grid, wave_re]
  have h0 : gridCos 0 x = 1 := by simp [gridCos, AddChar.map_zero_eq_one]
  simp only [cosineSum, id_eq, h0, mul_one, h]

/-- Fourier inversion on the grid, evaluated against an even multiplier. -/
private theorem grid_inversion (d : ZMod Q → ℝ) (he : ∀ n, d (-n) = d n)
    (S : Finset ℕ) (a : ℕ → ℝ) (a₀ : ℝ) :
    (∑ r : ZMod Q, d r * gridCoeff
      (fun x : ZMod Q => cosineSum S id a a₀ (x.val / (Q : ℝ))) r) =
      a₀ * d 0 + ∑ n ∈ S, a n * d (n : ZMod Q) := by
  have hc (r : ZMod Q) : gridCoeff
      (fun x : ZMod Q => cosineSum S id a a₀ (x.val / (Q : ℝ))) r =
      a₀ * gridCoeff (gridCos 0) r +
      ∑ n ∈ S, a n * gridCoeff (gridCos (n : ZMod Q)) r := by
    simp only [gridCoeff, grid_eval, add_mul, sum_mul, sum_add_distrib, add_div,
      mul_assoc, ← mul_sum, mul_div_assoc, sum_div]
    rw [sum_comm (s := univ) (t := S)]
    simp only [mul_sum]
  simp only [hc, mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm (s := univ) (t := S)]
  simp only [mul_left_comm (d _) a₀, mul_left_comm (d _) (a _), ← mul_sum,
    grid_cos_inversion d he]

/-- Each nonzero Fourier mode contributes at most exp(-s) times the
zeroth coefficient. There are exactly Q-1 such modes. -/
private theorem grid_error (f d : ZMod Q → ℝ) (hf : ∀ x, 0 ≤ f x) (hd : d 0 = 1)
    (s : ℝ) (hb : ∀ r, r ≠ 0 → |d r| ≤ Real.exp (-s)) :
    |(∑ r : ZMod Q, d r * gridCoeff f r) - gridCoeff f 0| ≤
      ((Q : ℝ) - 1) * Real.exp (-s) * gridCoeff f 0 := by
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod Q)), hd, one_mul, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_card_nsmul ((univ : Finset (ZMod Q)).erase 0)
    (fun r => |d r * gridCoeff f r|) (Real.exp (-s) * gridCoeff f 0) (fun r hr => by
      rw [abs_mul]
      exact mul_le_mul (hb r (mem_erase.mp hr).1) (gridCoeff_bound f hf r)
        (abs_nonneg _) (Real.exp_pos _).le)
  simpa [nsmul_eq_mul, ZMod.card, Nat.cast_sub (NeZero.pos Q), mul_assoc] using h

theorem grid_tail (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (Q : ℕ) [NeZero Q] (hQ : Q = ∏ p ∈ P, p) (S : Finset ℕ)
    (a : ℕ → ℝ) (a₀ s : ℝ) (hP : ∀ x, 0 ≤ cosineSum S id a a₀ x)
    (hs : Real.log (2 * (Q : ℝ)) ≤ s) :
    (exponentialPolynomial S a (missing P) a₀ s).re ≤
      2 * ((∑ x : ZMod Q, cosineSum S id a a₀ (x.val / (Q : ℝ))) / Q) := by
  let f (x : ZMod Q) := cosineSum S id a a₀ (x.val / (Q : ℝ))
  let d (r : ZMod Q) := Real.exp (-missing P r.val * s)
  have hdvd : ∀ p ∈ P, p ∣ Q := by
    intro p h
    rw [hQ]
    exact dvd_prod_of_mem id h
  have hzero : d 0 = 1 := by simp [d, missing]
  have he (n : ZMod Q) : d (-n) = d n := by
    by_cases hn : n = 0
    · simp [hn]
    have : NeZero n := ⟨hn⟩
    have hfilter : P.filter (fun p => ¬p ∣ (-n).val) = P.filter (fun p => ¬p ∣ n.val) := by
      refine filter_congr fun p h => ?_
      rw [ZMod.val_neg_of_ne_zero, Nat.dvd_sub_iff_right n.val_lt.le (hdvd p h)]
    simp only [d, missing, hfilter]
  have hd (n : ℕ) : d (n : ZMod Q) = Real.exp (-missing P n * s) := by
    have hfilter : P.filter (fun p => ¬p ∣ (n : ZMod Q).val) =
        P.filter (fun p => ¬p ∣ n) := by
      refine filter_congr fun p h => ?_
      rw [ZMod.val_natCast, Nat.dvd_mod_iff (hdvd p h)]
    simp only [d, missing, hfilter]
  have hsum : (∑ r : ZMod Q, d r * gridCoeff f r) =
      (exponentialPolynomial S a (missing P) a₀ s).re := by
    unfold f
    rw [grid_inversion d he, exponentialPolynomial_real, Squares.LowerBound.average]
    simp only [hzero, mul_one, hd]
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (NeZero.pos Q)
  have hs0 : 0 ≤ s := le_trans (Real.log_nonneg (by linarith : 1 ≤ 2 * (Q : ℝ))) hs
  have hb (r : ZMod Q) (hr : r ≠ 0) : |d r| ≤ Real.exp (-s) := by
    have hm := missing_ge_one hp (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hr))
      (r.val_lt.trans_eq hQ)
    unfold d
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_mul]
    exact neg_le_neg (le_mul_of_one_le_left hs0 hm)
  have hbound : ((Q : ℝ) - 1) * Real.exp (-s) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h := Real.exp_le_exp.mpr hs
    rw [Real.exp_log (by positivity)] at h
    linarith
  have hf : ∀ x, 0 ≤ f x := fun _ => hP _
  have hf0 : 0 ≤ gridCoeff f 0 := by
    rw [gridCoeff_zero]
    exact div_nonneg (sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)
  have ht := (le_abs_self _).trans (grid_error f d hf hzero s hb)
  rw [hsum] at ht
  change _ ≤ 2 * ((∑ x : ZMod Q, f x) / Q)
  rw [← gridCoeff_zero]
  linarith [mul_le_mul_of_nonneg_right hbound hf0]

end Intersective
