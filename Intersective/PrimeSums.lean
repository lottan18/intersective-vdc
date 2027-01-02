import Squares.Chebyshev
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Section 5. Weighted prime divisors -/
open Finset Real MeasureTheory
namespace Intersective

/-- Partial summation with a nonpositive power and Chebyshev's estimate. -/
theorem prime_power_sum {Y b : ℝ} (hy : 1 ≤ Y) (hb : -(1/2) ≤ b) (hb' : b ≤ 0) :
    (∑ p ∈ Nat.primesLE ⌊Y⌋₊, (p : ℝ)^b * log p) ≤ 8 * Y^(1 + b) := by
  let f := fun n : ℕ => if n.Prime then log (n : ℝ) else 0
  have hθ (t : ℝ) : (∑ n ∈ Icc 0 ⌊t⌋₊, f n) = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
  have ht (t : ℝ) (ht : 0 ≤ t) : (∑ n ∈ Icc 0 ⌊t⌋₊, f n) ≤ 4*t := by
    rw [hθ]
    exact (Chebyshev.theta_le_log4_mul_x ht).trans
      (mul_le_mul_of_nonneg_right (log_le_self (by norm_num)) ht)
  have hd : IntegrableOn (deriv (fun x : ℝ => x^b)) (Set.Icc 1 Y) := by
    simp_rw [show deriv (fun x : ℝ => x^b) = fun x => b * x^(b-1) from funext (fun x => deriv_rpow_const x b)]
    refine ContinuousOn.integrableOn_Icc ?_
    fun_prop (disch := grind)
  trans ∑ n ∈ Icc 0 ⌊Y⌋₊, (n : ℝ)^b * f n
  · have he : Nat.primesLE ⌊Y⌋₊ = (Icc 0 ⌊Y⌋₊).filter Nat.Prime := by
      ext p; simp [Nat.mem_primesLE]
    rw [he, sum_filter]
    exact le_of_eq (sum_congr rfl fun p _ => by simp [f])
  rw [sum_mul_eq_sub_integral_mul₀ f (by simp [f]) Y
    (fun t ht => (hasDerivAt_rpow_const (.inl (by linarith [ht.1]))).differentiableAt) hd,
    ← intervalIntegral.integral_of_le hy]
  have hi : (∫ t in (1:ℝ)..Y, (b*4) * t^b) ≤
      ∫ t in (1:ℝ)..Y, deriv (fun x : ℝ => x^b) t * ∑ n ∈ Icc 0 ⌊t⌋₊, f n := by
    refine intervalIntegral.integral_mono_on hy ?_ ?_ ?_
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy]
      refine ContinuousOn.integrableOn_Icc ?_
      fun_prop (disch := grind)
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy]
      exact integrableOn_mul_sum_Icc f (by norm_num) hd
    intro t h
    have hp : 0 < t := by linarith [h.1]
    rw [Real.deriv_rpow_const, rpow_sub_one hp.ne']
    refine le_trans ?_ (mul_le_mul_of_nonpos_left (ht t hp.le)
      (mul_nonpos_of_nonpos_of_nonneg hb' (by positivity)))
    apply le_of_eq
    field_simp
  rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by linarith)),
    one_rpow, add_comm b] at hi
  have yp : 0 < Y := by linarith
  have hu := mul_le_mul_of_nonneg_left (ht Y yp.le) (show 0 ≤ Y^b by positivity)
  rw [show Y^b * (4 * Y) = 4 * Y^(1+b) by rw [rpow_add yp, rpow_one]; ring] at hu
  have hz : -(4 * Y^(1+b)) ≤ b * 4 * ((Y^(1+b)-1) / (1+b)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ 1+2*b by linarith) (show 0 ≤ Y^(1+b) by positivity)]
  linarith

theorem prime_divisor_power {q : ℕ} {Y b : ℝ} (hq : 0 < q) (hlog : log q ≤ Y)
    (hy : 1 ≤ Y) (hb : -(1/2) ≤ b) (hb' : b ≤ 0) :
    (∑ p ∈ q.primeFactors, (p : ℝ)^b * log p) ≤ 9 * Y^(1 + b) := by
  have hqsum : (∑ p ∈ q.primeFactors, log p) ≤ Y := by
    rw [← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero),
      ← Nat.cast_prod]
    refine (log_le_log ?_ (Nat.cast_le.mpr (Nat.le_of_dvd hq q.prod_primeFactors_dvd))).trans hlog
    exact_mod_cast prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have yp : 0 < Y := by linarith
  rw [← sum_filter_add_sum_filter_not _ (fun p : ℕ => (p : ℝ) ≤ Y)]
  rw [show 9 * Y^(1+b) = 8 * Y^(1+b) + Y^(1+b) by ring]
  refine add_le_add (le_trans ?_ (prime_power_sum hy hb hb')) ?_
  · apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (mem_filter.mp hp).2,
        Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
    · exact fun p _ _ => mul_nonneg (by positivity) (log_natCast_nonneg _)
  rw [rpow_add yp, rpow_one, mul_comm Y]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hqsum (by positivity : 0 ≤ Y^b))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p : ℕ => ¬ (p : ℝ) ≤ Y) q.primeFactors)
    (fun p _ _ => mul_nonneg (by positivity) (log_natCast_nonneg _)))
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos yp (le_of_not_ge (mem_filter.mp hp).2) hb') (log_natCast_nonneg _)

/-- The logarithmically weighted bound used in Section 5 with a = 1/k. -/
theorem cheb1 {q : ℕ} {Y L a c : ℝ} (hq : 0 < q) (hlog : log q ≤ Y)
    (hy : 2 ≤ Y) (hL : Y ≤ L) (ha : 0 < a) (ha' : a ≤ 1/2)
    (hc : 0 ≤ c) (hc' : c ≤ a/4) :
    (∑ p ∈ q.primeFactors, (p : ℝ)^(c/L^a-a) * log p) ≤
      9 * exp (1/4) * Y^(1-a) := by
  have yp : 0 < Y := by linarith
  have lp : 0 < L := by linarith
  have hl := Real.one_le_rpow (by linarith : 1 ≤ L) ha.le
  have hs : c / L^a ≤ a := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hσ : 0 ≤ c / L^a := by positivity
  have he : Y^(c/L^a) ≤ exp (1/4) := by
    apply (Real.rpow_le_rpow yp.le hL hσ).trans
    rw [rpow_def_of_pos lp, exp_le_exp, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have := log_le_self (show 0 ≤ L^a by positivity)
    rw [log_rpow lp] at this
    nlinarith [mul_le_mul_of_nonneg_left hc' (log_nonneg (by linarith : 1 ≤ L))]
  apply (prime_divisor_power hq hlog (by linarith)
    (by linarith : -(1/2) ≤ c/L^a-a) (by linarith)).trans
  rw [show 1+(c/L^a-a) = c/L^a+(1-a) by ring, rpow_add yp, ← mul_assoc]
  gcongr

/-- The sum of p^(−a) over prime divisors of q, splitting at √Y. -/
theorem cheb2 {q : ℕ} {Y a : ℝ} (hq : 0 < q) (hlog : log q ≤ Y)
    (hy : 2 ≤ Y) (ha : 0 < a) (ha' : a ≤ 1/2) :
    (∑ p ∈ q.primeFactors, 1 / (p : ℝ)^a) ≤
      (8 + 18) * Y^(1-a) / log Y := by
  have yp : 0 < Y := by linarith
  have hsy : 1 ≤ √Y := Real.le_sqrt_of_sq_le (by linarith)
  have hl : 0 < log Y := log_pos (by linarith)
  have h₂' := prime_divisor_power hq hlog (by linarith) (by linarith : -(1/2) ≤ -a) (by linarith)
  rw [← sub_eq_add_neg] at h₂'
  have hs : log Y ≤ 4 * (√Y)^(1-a) := by
    have h := log_le_self (show 0 ≤ (√Y)^(1-a) by positivity)
    rw [log_rpow (by positivity), log_sqrt yp.le] at h
    nlinarith
  have he : (√Y)^(1-a) * (√Y)^(1-a) = Y^(1-a) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), Real.mul_self_sqrt yp.le]
  rw [le_div_iff₀ hl, ← sum_filter_add_sum_filter_not _ (fun p : ℕ => (p : ℝ) ≤ √Y),
    add_mul, add_mul]
  refine add_le_add ?_ ?_
  · have hsmall : (∑ p ∈ q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ √Y), 1 / (p : ℝ)^a) ≤
        2 * (√Y)^(1-a) := by
      let T := ⌊√Y⌋₊
      have ht : 1 ≤ T := Nat.le_floor (by simpa using hsy)
      have ht' : (T : ℝ) ≤ √Y := Nat.floor_le (by positivity)
      have hanti : AntitoneOn (fun t : ℝ => t ^ (-a)) (Set.Icc (↑(1:ℕ) : ℝ) T) :=
        fun x hx y _ hxy => rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx.1) hxy (by linarith)
      refine le_trans ?_ ((hanti.sum_le_integral_Ico ht).trans ?_)
      · simp_rw [add_comm _ (1 : ℕ)]
        rw [sum_Ico_add (fun n : ℕ => (n:ℝ)^(-a)) 1 T 1]
        refine (sum_le_sum (g := fun n : ℕ => (n:ℝ)^(-a)) fun p _ => ?_).trans
          (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity))
        · rw [rpow_neg (by positivity), one_div]
        · intro p hp
          obtain ⟨hm,hle⟩ := mem_filter.mp hp
          exact mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors hm).two_le, Nat.lt_succ_of_le (Nat.le_floor hle)⟩
      · rw [Nat.cast_one, integral_rpow (.inl (by linarith)), one_rpow, add_comm (-a),
          ← sub_eq_add_neg, div_le_iff₀ (by linarith : 0 < 1-a)]
        have hle := rpow_le_rpow (Nat.cast_nonneg T) ht' (by linarith : 0 ≤ 1-a)
        nlinarith [show 0 ≤ (√Y)^(1-a) by positivity]
    have hh := mul_le_mul hsmall hs hl.le (by positivity)
    rw [← he]
    linarith only [hh]
  · rw [sum_mul]
    apply le_trans _ (show 2 * (9 * Y^(1-a)) ≤ 18 * Y^(1-a) by linarith)
    apply le_trans _ (mul_le_mul_of_nonneg_left h₂' (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun p : ℕ => ¬ (p : ℝ) ≤ √Y) q.primeFactors)
      (fun p _ _ => mul_nonneg (by norm_num) (mul_nonneg (by positivity) (log_natCast_nonneg _))))
    refine sum_le_sum fun p hp => ?_
    have h := log_le_log (by positivity : 0 < √Y) (le_of_not_ge (mem_filter.mp hp).2)
    rw [log_sqrt yp.le] at h
    rw [rpow_neg (by positivity), one_div, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Both prime divisor estimates in Section 5 with explicit constants. -/
theorem prime_sums {q k : ℕ} {Y L c₀ : ℝ} (hk : 2 ≤ k) (hY : 2 ≤ Y) (hL : Y ≤ L)
    (hc : 0 ≤ c₀) (hc' : c₀ ≤ 1/(4*(k : ℝ))) (hq : 0 < q) (hlog : log q ≤ Y) :
    let a := 1 / (k : ℝ)
    let σ := c₀ / L^a
    (∑ p ∈ q.primeFactors, (p : ℝ)^(σ-a) * log p) ≤ 9 * exp (1/4) * Y^(1-a) ∧
    (∑ p ∈ q.primeFactors, 1 / (p : ℝ)^a) ≤ (8 + 18) * Y^(1-a) / log Y := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < 1 / (k : ℝ) := one_div_pos.mpr (by linarith)
  have ha' := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hk'
  exact ⟨cheb1 hq hlog hY hL ha ha' hc (by convert hc' using 1; ring),
    cheb2 hq hlog hY ha ha'⟩

end Intersective
