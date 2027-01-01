import Intersective.RetainedCoefficient

/-! # Grouping the retained frequencies

There are only Q classes Q^d r modulo Q^(d+1). The coefficient b₀
is the value of the next polynomial at zero. At time log(2Q), the
sum over all other classes has magnitude at most b₀.
-/
noncomputable section
open Finset Real Squares.LowerAnalytic
namespace Intersective.Retained

variable {Q : ℕ} [NeZero Q]

private theorem pair_sum (g : ZMod Q → ℝ) (he : ∀ r, g (-r) = g r) (m : ZMod Q) :
    (∑ r : ZMod Q, g r * pairCoeff m r) = g m := by
  simp only [pairCoeff,← mul_div_assoc,mul_add,mul_ite,mul_one,mul_zero,← sum_div,
    sum_add_distrib,sum_ite_eq,mem_univ,ite_true,he]
  ring

/-- Grouping by the signed class of each frequency, against an even multiplier. -/
theorem b_sum (g : ZMod Q → ℝ) (he : ∀ r, g (-r) = g r)
    (S : Finset ℕ) (d : ℕ) (a : ℕ → ℝ) (a₀ : ℝ) :
    (∑ r : ZMod Q, g r * b S Q d a a₀ r) =
      a₀ * g 0 + ∑ n ∈ support S Q d, a n * g (n / Q^d : ℕ) := by
  simp only [b,mul_add,mul_ite,mul_zero,mul_sum,sum_add_distrib,sum_ite_eq',mem_univ,
    ite_true,mul_comm (g 0) a₀]
  rw [sum_comm (s := univ)]
  simp only [mul_left_comm (g _) (a _),← mul_sum,pair_sum g he]

section Walk
variable {P : Finset ℕ} [∀ i : ↥P, Fact i.val.Prime] (hQ : Q = ∏ p ∈ P, p)
    {S : Finset ℕ} {d : ℕ} {a : ℕ → ℝ} {a₀ : ℝ}
    (hP : ∀ x, 0 ≤ retained S Q d a a₀ x)

include hQ hP in
theorem first_bound :
    retained S Q d a a₀ 0 / Q ≤ retained S Q (d+1) a a₀ 0 := by
  have hsum : (∑ r : ZMod Q, b S Q d a a₀ r) = retained S Q d a a₀ 0 := by
    simpa only [one_mul,mul_one,expand,tone_zero] using
      b_sum (Q := Q) (fun _ => 1) (fun _ => rfl) S d a a₀
  rw [← hsum,← b_zero,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos Q)),mul_comm]
  have h := sum_le_card_nsmul (univ : Finset (ZMod Q)) (b S Q d a a₀) (b S Q d a a₀ 0)
    (fun r _ => (le_abs_self _).trans (b_bound hQ hP r))
  simpa only [card_univ,ZMod.card,nsmul_eq_mul] using h

include hQ in
/-- The expansion of F(s) in the Q grouped coefficients. -/
theorem grouped (S : Finset ℕ) (d : ℕ) (a : ℕ → ℝ) (a₀ s : ℝ) :
    (exponentialPolynomial (support S Q d) a (M P d) a₀ s).re =
      ∑ r : ZMod Q, exp (-missing P r.val * s) * b S Q d a a₀ r := by
  have hp (p : ℕ) (hm : p ∈ P) : p.Prime := (Fact.out : (⟨p,hm⟩ : ↥P).val.Prime)
  have hdvd (p : ℕ) (hm : p ∈ P) : p ∣ Q := by
    rw [hQ]
    exact dvd_prod_of_mem (fun p => p) hm
  have he (r : ZMod Q) : missing P (-r).val = missing P r.val := by
    by_cases hr : r = 0
    · simp [hr]
    let : NeZero r := ⟨hr⟩
    unfold missing
    congr 2
    refine filter_congr fun p hm => ?_
    rw [ZMod.val_neg_of_ne_zero,Nat.dvd_sub_iff_right r.val_lt.le (hdvd p hm)]
  have he' (m : ℕ) : missing P (m : ZMod Q).val = missing P m := by
    unfold missing
    congr 2
    refine filter_congr fun p hm => ?_
    rw [ZMod.val_natCast,Nat.dvd_mod_iff (hdvd p hm)]
  rw [b_sum (fun r : ZMod Q => exp (-missing P r.val * s))
    (fun r => by rw [he]),exponentialPolynomial_real,Squares.LowerBound.average]
  have hz : missing P (0 : ZMod Q).val = 0 := by simp [missing]
  rw [hz,neg_zero,zero_mul,exp_zero,mul_one]
  refine congrArg (a₀ + ·) (sum_congr rfl fun n hn => ?_)
  rw [M_eq hp hQ (mem_support.mp hn).2,he']

include hQ hP in
theorem error_bound {s : ℝ} (hs : 0 ≤ s) :
    |(exponentialPolynomial (support S Q d) a (M P d) a₀ s).re - b S Q d a a₀ 0| ≤
      ((Q:ℝ)-1) * exp (-s) * b S Q d a a₀ 0 := by
  have hp (p : ℕ) (hm : p ∈ P) : p.Prime := (Fact.out : (⟨p,hm⟩ : ↥P).val.Prime)
  have hz : missing P (0 : ZMod Q).val = 0 := by simp [missing]
  rw [grouped hQ,← sum_erase_add _ _ (mem_univ (0:ZMod Q)),hz,neg_zero,zero_mul,exp_zero,
    one_mul,add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_card_nsmul ((univ : Finset (ZMod Q)).erase 0)
    (fun r => |exp (-missing P r.val * s) * b S Q d a a₀ r|) (exp (-s) * b S Q d a a₀ 0)
    (fun r hr => by
      have hr' := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (mem_erase.mp hr).1)
      have hm := missing_ge_one hp hr' (r.val_lt.trans_eq hQ)
      rw [abs_mul,abs_of_pos (exp_pos _)]
      refine mul_le_mul ?_ (b_bound hQ hP r) (abs_nonneg _) (exp_pos _).le
      rw [exp_le_exp,neg_mul]
      exact neg_le_neg (le_mul_of_one_le_left hs hm))
  simpa [nsmul_eq_mul,ZMod.card,Nat.cast_sub (NeZero.pos Q),mul_assoc] using h

include hQ hP in
theorem late {s : ℝ} (hs : log (2*(Q:ℝ)) ≤ s) :
    (exponentialPolynomial (support S Q d) a (M P d) a₀ s).re ≤
      2 * retained S Q (d+1) a a₀ 0 := by
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast (NeZero.pos Q)
  have hs0 : 0 ≤ s := (log_nonneg (by linarith : 1 ≤ 2*(Q:ℝ))).trans hs
  have hbound : ((Q:ℝ)-1) * exp (-s) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have h := exp_le_exp.mpr hs
    rw [exp_log (by positivity)] at h
    linarith
  have hb := (abs_nonneg _).trans (b_bound hQ hP 0)
  have ht := (le_abs_self _).trans (error_bound hQ hP hs0)
  rw [← b_zero]
  linarith [mul_le_mul_of_nonneg_right hbound hb]

end Walk
end Intersective.Retained
