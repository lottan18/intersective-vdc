import Intersective.PrimeCRTDefs

/-!
# The local averages for shifted primes

The two integers excluded from t ↦ (1+t,1−t) are ±1.  For an odd
prime the three exceptional values 0, 1 and −1 are distinct, and
orthogonality leaves the nonnegative factor |1−e(a/s)|²/s.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Intersective.Shifted

variable {s : ℕ}

theorem w_nonneg (s : ℕ) (t : ZMod s) : 0 ≤ w s t := by
  unfold w
  split_ifs <;> positivity

theorem w_neg (s : ℕ) (t : ZMod s) : w s (-t) = w s t := by
  simp only [w, neg_zero, neg_eq_iff_eq_neg, neg_neg, or_comm]

theorem w_one [Fact s.Prime] : w s 1 = 0 := by simp [w]

theorem w_neg_one [Fact s.Prime] : w s (-1) = 0 := by rw [w_neg, w_one]

theorem w_zero (hs : 2 < s) : w s 0 = 3 / (s : ℝ) := by
  simp [w, hs.ne']

theorem w_admissible {t : ZMod s} (hs : 2 < s) (h0 : t ≠ 0)
    (h1 : t ≠ 1) (hm : t ≠ -1) : w s t = 1 / (s : ℝ) := by
  simp [w, hs.ne', h0, h1, hm]

theorem w_two (t : ZMod 2) : w 2 t = if t = 0 then 1 else 0 := by simp [w]

/-- Give the pair at t = 0 weight z and every other admissible pair weight u. -/
def twoWeights (z u : ℝ) (t : ZMod s) : ℝ :=
  if t = 0 then z else if t = 1 ∨ t = -1 then 0 else u

theorem twoWeights_apply [Fact s.Prime] (hs : 2 < s) (z u : ℝ) (f : ZMod s → ℂ) :
    ∑ t : ZMod s, (twoWeights z u t : ℂ) * f t =
      (z : ℂ) * f 0 + (u : ℂ) * ((∑ t, f t) - f 0 - f 1 - f (-1)) := by
  let : Fact (2 < s) := ⟨hs⟩
  have hm : (-1 : ZMod s) ≠ 1 := ZMod.neg_one_ne_one
  calc
    _ = ∑ t : ZMod s, ((if t = 0 then (z : ℂ) * f t else 0) +
        (u : ℂ) * (f t - (if t = 0 then f t else 0) -
          (if t = 1 then f t else 0) - (if t = -1 then f t else 0))) := by
        refine sum_congr rfl fun t _ => ?_
        by_cases h0 : t = 0
        · subst t
          simp [twoWeights]
        by_cases h1 : t = 1
        · subst t
          simp [hm.symm, twoWeights]
        by_cases hn : t = -1
        · subst t
          simp [hm, twoWeights]
        simp [twoWeights, h0, h1, hn]
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib]
        simp

theorem twoWeights_sum [Fact s.Prime] (hs : 2 < s) (z u : ℝ) :
    ∑ t : ZMod s, twoWeights z u t = z + ((s : ℝ) - 3) * u := by
  have hw := twoWeights_apply hs z u (fun _ => 1)
  simp only [mul_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    ← Complex.ofReal_sum] at hw
  apply Complex.ofReal_injective
  rw [hw]
  push_cast
  ring

/-- Setting z = 3u makes the constant term in the Fourier calculation vanish.
Normalization then determines both weights. -/
theorem solve_weights [Fact s.Prime] (hs : 2 < s) (z u : ℝ) :
    (z = 3*u ∧ ∑ t : ZMod s, twoWeights z u t = 1) ↔
      (z = 3/(s : ℝ) ∧ u = 1/(s : ℝ)) := by
  rw [twoWeights_sum hs]
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨rfl,h⟩
    have hu : u = 1/(s : ℝ) := by
      apply (eq_div_iff hs0).mpr
      linarith
    rw [hu]
    exact ⟨by ring, rfl⟩
  · rintro ⟨rfl,rfl⟩
    constructor <;> field_simp
    ring

theorem w_eq_twoWeights (hs : 2 < s) :
    w s = twoWeights (3/(s:ℝ)) (1/(s:ℝ)) := by
  funext t
  simp only [w, ite_eq_right hs.ne', twoWeights]

theorem w_sum_apply [Fact s.Prime] (hs : 2 < s) (f : ZMod s → ℂ) :
    ∑ t : ZMod s, (w s t : ℂ) * f t =
      ((∑ t : ZMod s, f t) + 2 * f 0 - f 1 - f (-1)) / (s : ℂ) := by
  rw [w_eq_twoWeights hs, twoWeights_apply hs]
  push_cast
  ring

theorem w_sum [hs : Fact s.Prime] : ∑ t : ZMod s, w s t = 1 := by
  by_cases h : s = 2
  · subst s
    simp [w_two]
  have ht : 2 < s := lt_of_le_of_ne hs.out.two_le (Ne.symm h)
  rw [w_eq_twoWeights ht]
  exact ((solve_weights ht _ _).mpr ⟨rfl,rfl⟩).2

theorem sum_units [NeZero s] (f : ZMod s → ℂ) :
    ∑ y : (ZMod s)ˣ, f y = ∑ y : ZMod s with IsUnit y, f y := by
  refine sum_bij (fun y _ => (y : ZMod s)) (fun y _ => ?_)
    (fun y _ z _ h => Units.ext h) (fun y hy => ?_) (fun y _ => rfl)
  · exact mem_filter.mpr ⟨mem_univ _, y.isUnit⟩
  · exact ⟨(mem_filter.mp hy).2.unit, mem_univ _, rfl⟩

theorem unitMean_shift [hs : Fact s.Prime] (f : ZMod s → ℂ) :
    unitMean s (fun y => f (y-1)) =
      ((∑ t, f t) - f (-1)) / ((s : ℂ)-1) := by
  rw [unitMean_eq_sum, sum_units (s := s) (fun y => f (y - 1)), Nat.totient_prime hs.out,
    Nat.cast_sub hs.out.one_le, Nat.cast_one]
  have htotal : (∑ y : ZMod s, f (y-1)) = ∑ t, f t :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod s)) f
  congr 1
  rw [← htotal, Fintype.sum_eq_add_sum_compl 0]
  have hz : (univ.filter (fun y : ZMod s => IsUnit y)) = {0}ᶜ := by
    ext y
    simp [isUnit_iff_ne_zero]

  rw [hz]
  simp

theorem U_mean_apply [hs : Fact s.Prime] (f : ZMod s → ℂ) :
    unitMean s (fun y => (Umod s (y-1) : ℂ) * f (y-1)) =
      ∑ t, (w s t : ℂ) * f t := by
  have hn : (s : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hs.out.ne_one
  rw [unitMean_shift (fun t => (Umod s t : ℂ) * f t)]
  simp only [Umod, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_natCast, mul_assoc, w_neg_one, Complex.ofReal_zero,
    zero_mul, mul_zero, sub_zero, ← mul_sum]
  exact mul_div_cancel_left₀ _ hn

theorem U_mean [Fact s.Prime] : unitMean s (fun y => (Umod s (y-1) : ℂ)) = 1 := by
  simpa only [mul_one, ← Complex.ofReal_sum, w_sum, Complex.ofReal_one]
    using U_mean_apply (s := s) (fun _ => 1)

theorem unitMean_one [NeZero s] : unitMean s (fun _ => 1) = 1 := by
  rw [unitMean_eq_sum, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos s)).ne')

theorem unitMean_sub [NeZero s] (f g : ZMod s → ℂ) :
    unitMean s (fun y => f y - g y) = unitMean s f - unitMean s g := by
  simp only [unitMean_eq_sum, sum_sub_distrib, sub_div]

theorem U_sub_mean [Fact s.Prime] :
    unitMean s (fun y => ((Umod s (y-1) - 1 : ℝ) : ℂ)) = 0 := by
  simp only [Complex.ofReal_sub, Complex.ofReal_one, unitMean_sub, U_mean, unitMean_one, sub_self]

end Intersective.Shifted
