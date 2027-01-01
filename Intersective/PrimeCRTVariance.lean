import Intersective.PrimeCRTSquarefree

/-! # Appendix B. Second moments of the shifted-prime weights

The mean of |U−1|² on units is 0 at 2 and (5s−6)/s² at each odd
prime s. Passing from the modulus M = lcm(d,q) to d and using the
Chinese remainder theorem then gives the product formula.
-/

noncomputable section
open Finset
namespace Intersective.Shifted

variable {a : ℤ} {s d q M : ℕ}

private theorem totient_cast_ne_zero (n : ℕ) [NeZero n] : (n.totient : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne'

/-- Units modulo M project uniformly onto the units modulo d. -/
theorem unitMean_map [NeZero M] [NeZero d] (hd : d ∣ M) (f : ZMod d → ℂ) :
    unitMean M (fun x => f (ZMod.cast x)) = unitMean d f := by
  let π := ZMod.unitsMap hd
  have hl (y : (ZMod d)ˣ) :
      (∑ x : (ZMod M)ˣ, f (π x * y : (ZMod d)ˣ)) = ∑ x : (ZMod M)ˣ, f (π x) := by
    obtain ⟨t,rfl⟩ := ZMod.unitsMap_surjective hd y
    simpa only [π, Equiv.coe_mulRight, map_mul]
      using Equiv.sum_comp (Equiv.mulRight t) (fun x => f (π x))
  have hr (x : (ZMod M)ˣ) :
      (∑ y : (ZMod d)ˣ, f (π x * y : (ZMod d)ˣ)) = ∑ y : (ZMod d)ˣ, f y :=
    Equiv.sum_comp (Equiv.mulLeft (π x)) (fun y => f y)
  have he := sum_comm (s := (univ : Finset (ZMod M)ˣ))
    (t := (univ : Finset (ZMod d)ˣ)) (f := fun x y => f (π x * y : (ZMod d)ˣ))
  simp only [hl, hr, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul] at he
  rw [unitMean_eq_sum, unitMean_eq_sum, div_eq_div_iff (totient_cast_ne_zero M)
    (totient_cast_ne_zero d), mul_comm, mul_comm _ (M.totient : ℂ)]
  simpa only [π, ZMod.unitsMap_val] using he.symm

theorem unitMean_map_shift [NeZero M] [NeZero d] (hd : d ∣ M) (f : ZMod d → ℂ) :
    unitMean M (fun x => f (ZMod.cast (x-1))) = unitMean d (fun x => f (x-1)) := by
  rw [← unitMean_map hd]
  simp only [ZMod.cast_sub hd, ZMod.cast_one hd]

/-- A product of prime-periodic functions over units, even when the
ambient modulus is not squarefree. -/
theorem unitMean_prod_lift [NeZero M] (hd : Squarefree d) (hdM : d ∣ M)
    (f : (p : ℕ) → ZMod p → ℂ) :
    unitMean M (fun y => ∏ p ∈ d.primeFactors, f p (ZMod.cast (y-1))) =
      ∏ p ∈ d.primeFactors, unitMean p (fun y => f p (y-1)) := by
  let : NeZero d := ⟨hd.ne_zero⟩
  rw [← unitMean_prod_shift hd f, ← unitMean_map_shift hdM
    (fun z => ∏ p ∈ d.primeFactors, f p (ZMod.cast z))]
  refine congrArg (unitMean M) (funext fun y => prod_congr rfl fun p hp => ?_)
  rw [cast_cast (Nat.mem_primeFactors.mp hp).2.1 hdM]

theorem U_sub_abs_le [hs : Fact s.Prime] (t : ZMod s) : |Umod s t - 1| ≤ 2 := by
  have h1 : 1 ≤ (s : ℝ) := by exact_mod_cast hs.out.one_le
  have h2 : 0 < (s : ℝ) := by positivity
  have h3 : 0 ≤ Umod s t := mul_nonneg (sub_nonneg.mpr h1) (w_nonneg _ _)
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  by_cases h : s = 2
  · subst s
    simp only [Umod, w_two]
    split <;> norm_num
  have hw : w s t ≤ 3 / (s : ℝ) := by
    unfold w
    rw [ite_eq_right h]
    split_ifs
    · exact le_rfl
    · positivity
    · exact div_le_div_of_nonneg_right (by norm_num) h2.le
  have h := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr h1)
  unfold Umod
  apply le_trans (sub_le_sub h (le_refl (1:ℝ)))
  field_simp
  linarith


/-- The local variance, allowing the exceptional prime two. -/
def variance (s : ℕ) : ℝ := if s = 2 then 0 else (5 * s - 6) / (s : ℝ)^2

theorem variance_nonneg [hs : Fact s.Prime] : 0 ≤ variance s := by
  have ht : (2 : ℝ) ≤ s := by exact_mod_cast hs.out.two_le
  rw [variance]
  split
  · exact le_rfl
  · exact div_nonneg (by linarith) (sq_nonneg _)

theorem variance_le [Fact s.Prime] : variance s ≤ 5 / (s : ℝ) := by
  rw [variance]
  split
  · positivity
  · have hpos : (0 : ℝ) < s := Nat.cast_pos.mpr (Fact.out : s.Prime).pos
    field_simp
    linarith

theorem U_variance [hs : Fact s.Prime] :
    unitMean s (fun y => (((Umod s (y-1) : ℂ) - 1)^2)) = (variance s : ℂ) := by
  have hid (z : ℂ) : (z - 1)^2 = (z*z - z) - (z-1) := by ring
  simp only [hid, unitMean_sub, U_mean, unitMean_one, sub_self, sub_zero]
  rw [U_mean_apply (fun t => (Umod s t : ℂ))]
  by_cases h : s = 2
  · subst s
    simp only [variance, ite_true, w_two]
    rw [sum_eq_single (0 : ZMod 2)]
    · norm_num [Umod, w_two]
    · intro t _ ht
      simp [ht]
    · simp
  have h' : 2 < s := lt_of_le_of_ne hs.out.two_le (Ne.symm h)
  rw [w_sum_apply h' (fun t => (Umod s t : ℂ))]
  have hsum : (∑ t : ZMod s, Umod s t) = (s : ℝ) - 1 := by
    simp only [Umod, ← mul_sum, w_sum, mul_one]
  rw [← Complex.ofReal_sum, hsum]
  simp only [Umod, w_one, w_neg_one, w_zero h', variance, ite_eq_right h]
  push_cast
  have hn : (s : ℂ) ≠ 0 := NeZero.ne _
  field_simp
  ring

/-- The function expanded on units modulo M = lcm(d,q). -/
def amp (a : ℤ) (q d : ℕ) (y : ZMod (d.lcm q)) : ℂ :=
  (∏ s ∈ d.primeFactors, ((Umod s (ZMod.cast (y - 1)) : ℂ) - 1)) *
    phase a q (ZMod.cast (y - 1))

theorem amp_norm (hq : 0 < q) (y : ZMod (d.lcm q)) :
    ‖amp a q d y‖ = ∏ s ∈ d.primeFactors, |Umod s (ZMod.cast (y-1)) - 1| := by
  let : NeZero q := ⟨hq.ne'⟩
  simp only [amp, norm_mul, norm_prod, phase_norm, mul_one]
  refine prod_congr rfl fun p _ => ?_
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem amp_bound (hq : 0 < q) (y : ZMod (d.lcm q)) :
    ‖amp a q d y‖ ≤ 2 ^ d.primeFactors.card := by
  rw [amp_norm hq, ← prod_const]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s hs => ?_
  let : Fact s.Prime := ⟨Nat.prime_of_mem_primeFactors hs⟩
  exact U_sub_abs_le _

theorem amp_sq_mean (hq : 0 < q) (hd : Squarefree d) :
    unitMean (d.lcm q) (fun y => ((‖amp a q d y‖^2 : ℝ) : ℂ)) =
      ((∏ p ∈ d.primeFactors, variance p : ℝ) : ℂ) := by
  let : NeZero (d.lcm q) := ⟨Nat.lcm_ne_zero hd.ne_zero hq.ne'⟩
  let f (p : ℕ) (t : ZMod p) : ℂ := ((Umod p t : ℂ) - 1)^2
  calc
    _ = unitMean (d.lcm q) (fun y => ∏ p ∈ d.primeFactors, f p (ZMod.cast (y-1))) := by
      refine congrArg (unitMean _) (funext fun y => ?_)
      rw [amp_norm hq, ← prod_pow, Complex.ofReal_prod]
      refine prod_congr rfl fun p _ => ?_
      rw [sq_abs, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
    _ = _ := by
      rw [unitMean_prod_lift hd (Nat.dvd_lcm_left _ _) f, Complex.ofReal_prod]
      refine prod_congr rfl fun p hp => ?_
      let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      exact U_variance

theorem prod_variance_le (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, variance p) ≤ 5 ^ d.primeFactors.card / (d : ℝ) := by
  calc
    _ ≤ ∏ p ∈ d.primeFactors, 5 / (p : ℝ) := by
      apply prod_le_prod₀
      · intro p hp
        let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
        exact variance_nonneg
      · intro p hp
        let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
        exact variance_le
    _ = _ := by
      rw [prod_div_distrib, prod_const, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

end Intersective.Shifted
