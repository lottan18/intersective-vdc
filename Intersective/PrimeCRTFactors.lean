import Intersective.PrimeCRTLocal

/-! # The two prime factors in Section 10.1 -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Intersective.Shifted

/-- No restriction at s. -/
def S0 (s A : ℕ) : ℂ := unitMean s (fun y => phase A s (y-1))

/-- Weighted progression at s. -/
def S1 (s A : ℕ) : ℂ :=
  unitMean s (fun y => (Umod s (y-1) : ℂ) * phase A s (y-1))

variable {s A : ℕ}

theorem phase_zero [NeZero s] (a : ℤ) : phase a s 0 = 1 := by
  rw [phase_eq, mul_zero, AddChar.map_zero_eq_one]

theorem phase_neg [NeZero s] (a : ℤ) (t : ZMod s) :
    phase a s (-t) = conj (phase a s t) := by
  rw [phase_eq, phase_eq, mul_neg, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem phase_norm [NeZero s] (a : ℤ) (t : ZMod s) : ‖phase a s t‖ = 1 := by
  rw [phase_eq, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem phase_sum [Fact s.Prime] (h : A.Coprime s) : ∑ t : ZMod s, phase A s t = 0 := by
  have hne : (A : ZMod s) ≠ 0 := ((ZMod.isUnit_iff_coprime A s).mpr h).ne_zero
  simp only [phase_eq, Int.cast_natCast, mul_comm (A : ZMod s),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar s), ite_eq_right hne, Nat.cast_zero]

theorem S0_eq [Fact s.Prime] (h : A.Coprime s) :
    S0 s A = -(phase A s (-1)) / ((s : ℂ) - 1) := by
  rw [S0, unitMean_shift (fun t => phase A s t), phase_sum h, zero_sub]

theorem S0_bound [hs : Fact s.Prime] (h : A.Coprime s) :
    ‖S0 s A‖ ≤ 2 / (s : ℝ) := by
  have hs2 : 2 ≤ (s : ℝ) := by exact_mod_cast hs.out.two_le
  have hn : 0 < (s : ℝ) - 1 := by linarith
  rw [S0_eq h, norm_div, norm_neg, phase_norm,
    show (s : ℂ) - 1 = (((s : ℝ) - 1 : ℝ) : ℂ) by simp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
  rw [div_le_div_iff₀ hn (by linarith : (0:ℝ) < s)]
  linarith

theorem S1_eq_sum [Fact s.Prime] (A : ℕ) :
    S1 s A = ∑ t, (w s t : ℂ) * phase A s t :=
  U_mean_apply (fun t => phase A s t)

/-- Averaging over the pair of conjugates has the same effect as
averaging over the first of the two progressions. -/
theorem S1_eq_pairs [Fact s.Prime] (A : ℕ) :
    S1 s A = ∑ t, (w s t : ℂ) * ((phase A s t + phase A s (-t)) / 2) := by
  have h : (∑ t, (w s t : ℂ) * phase A s (-t)) = S1 s A := by
    rw [S1_eq_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun t => ?_
    change _ = (w s (-t) : ℂ) * phase A s (-t)
    rw [w_neg]
  simp_rw [← mul_div_assoc, mul_add]
  rw [← sum_div, sum_add_distrib, h, ← S1_eq_sum]
  ring

theorem S1_two (A : ℕ) : S1 2 A = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [S1_eq_sum]
  rw [Fintype.sum_eq_single (0 : ZMod 2)]
  · simp [w_two, phase_zero]
  · intro t ht
    simp [w_two, ht]

/-- The pair (1,1) contributes z at every frequency. For the other
admissible pairs we use a common weight u. The choice z = 3u leaves
a nonnegative multiple of a squared absolute value. -/
theorem twoWeights_fourier [Fact s.Prime] (hs : 2 < s) (h : A.Coprime s) (z u : ℝ) :
    ∑ t : ZMod s, (twoWeights z u t : ℂ) * phase A s t =
      ((z - 3*u + u * ‖1 - phase A s 1‖^2 : ℝ) : ℂ) := by
  rw [twoWeights_apply hs, phase_sum h, phase_zero, phase_neg,
    ← Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.mul_conj, map_sub, map_one]
  have hc : phase A s 1 * conj (phase A s 1) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm]
    simp
  push_cast
  linear_combination -(u : ℂ) * hc

/-- The normalized choice of the weights in Section 10.1. -/
theorem S1_eq [Fact s.Prime] (hs : 2 < s) (h : A.Coprime s) :
    S1 s A = ((‖1 - phase A s 1‖^2 / (s : ℝ) : ℝ) : ℂ) := by
  rw [S1_eq_sum, w_eq_twoWeights hs, twoWeights_fourier hs h]
  congr 1
  ring

theorem S1_bounds [hs : Fact s.Prime] (h : A.Coprime s) :
    ‖S1 s A‖ ≤ 4 / (s : ℝ) ∧ (S1 s A).im = 0 ∧ 0 ≤ (S1 s A).re := by
  by_cases he : s = 2
  · subst s
    rw [S1_two]
    norm_num
  have h2 : 2 < s := lt_of_le_of_ne hs.out.two_le (Ne.symm he)
  rw [S1_eq h2 h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity), rfl, by positivity⟩
  have hu : ‖1 - phase A s 1‖ ≤ 2 := by
    have hc := norm_sub_le (1:ℂ) (phase A s 1)
    rw [norm_one, phase_norm] at hc
    linarith
  nlinarith [norm_nonneg (1 - phase A s 1)]

end Intersective.Shifted
