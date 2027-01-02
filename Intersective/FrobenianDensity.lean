import Intersective.DensityBand
import ExternalPNT.ArithmeticProgressionChebyshevPNT

/-! # Appendix F. From relative density to the number of primes in a band

The prime number theorem used here is the modulus-one case of the
fixed-progression theorem from the squares archive. No density theorem
is used in this file.
-/

open Filter Real Finset Asymptotics
open scoped Topology Classical
noncomputable section
namespace Intersective

/-- Natural density relative to the set of primes. -/
def PrimeDensity (B : ℕ → Prop) (d : ℝ) : Prop :=
  Tendsto (fun y : ℝ => ((bandFromZero B y).card : ℝ) / Nat.primeCounting ⌊y⌋₊)
    atTop (𝓝 d)

/-- Unweighted PNT, from the modulus-one case and partial summation. -/
theorem prime_counting_asymptotic :
    (fun y : ℝ => (Nat.primeCounting ⌊y⌋₊ : ℝ)) ~[atTop] (fun y => y / log y) := by
  have htheta : Chebyshev.theta ~[atTop] (fun y => y) := by
    have he : Chebyshev.theta = Erdos279.progressionTheta 1 0 := by
      funext y
      rw [Chebyshev.theta_eq_sum_primesLE]
      have hp : Nat.primesLE ⌊y⌋₊ = (Iic ⌊y⌋₊).filter Nat.Prime := by
        ext n
        simp [Nat.mem_primesLE]
      simp [Erdos279.progressionTheta, hp, Nat.mod_one]
    rw [he]
    simpa using Erdos279.progressionTheta_isEquivalent (q := 1) (a := 0) (by decide) (by decide)
  have h := htheta.div (IsEquivalent.refl : Real.log ~[atTop] Real.log)
  refine (h.add_isLittleO Chebyshev.integral_theta_div_log_sq_isLittleO).congr_left ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
  exact (Chebyshev.primeCounting_eq_theta_div_log_add_integral hy).symm

/-- A set of primes of positive relative density d has counting function
asymptotic to d y / log y. -/
theorem PrimeDensity.count_asymptotic {B : ℕ → Prop} {d : ℝ} (h : PrimeDensity B d)
    (hd : 0 < d) :
    (fun y : ℝ => ((bandFromZero B y).card : ℝ)) ~[atTop] (fun y => d * y / log y) := by
  have hr := (isEquivalent_const_iff_tendsto hd.ne').mpr h
  refine ((hr.mul prime_counting_asymptotic).congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    have hp : 0 < Nat.primeCounting ⌊y⌋₊ := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact card_pos.mpr ⟨2, Nat.mem_primesLE.mpr
        ⟨Nat.le_floor (by simpa using hy), Nat.prime_two⟩⟩
    exact div_mul_cancel₀ _ (by positivity : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≠ 0)
  · exact Eventually.of_forall fun y => (mul_div_assoc d y (log y)).symm

theorem bandFromZero_eq_union (B : ℕ → Prop) {y : ℝ} (hy : 0 ≤ y) :
    bandFromZero B y = bandFromZero B (y/2) ∪ band B y := by
  ext p
  simp only [bandFromZero, mem_filter, Nat.mem_primesLE, mem_union, mem_band]
  rw [Nat.le_floor_iff hy, Nat.le_floor_iff (by positivity : 0 ≤ y/2)]
  constructor
  · rintro ⟨⟨hp, hprime⟩, hB⟩
    rcases le_or_gt (p : ℝ) (y/2) with h | h
    · exact Or.inl ⟨⟨h, hprime⟩, hB⟩
    · exact Or.inr ⟨hprime, h, hp, hB⟩
  · rintro (⟨⟨hp, hprime⟩, hB⟩ | ⟨hprime, _, hp, hB⟩)
    · exact ⟨⟨by linarith, hprime⟩, hB⟩
    · exact ⟨⟨hp, hprime⟩, hB⟩

theorem band_card_eq_sub (B : ℕ → Prop) {y : ℝ} (hy : 0 ≤ y) :
    ((band B y).card : ℝ) =
      ((bandFromZero B y).card : ℝ) - ((bandFromZero B (y/2)).card : ℝ) := by
  have hd : Disjoint (bandFromZero B (y/2)) (band B y) := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    have hpy := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
    exact (mem_band.mp hp').2.1.not_ge ((Nat.le_floor_iff (by positivity)).mp hpy)
  rw [bandFromZero_eq_union B hy, card_union_of_disjoint hd, Nat.cast_add, add_sub_cancel_left]

/-- A dyadic asymptotic implying the lower bound at the end of Appendix F. -/
theorem PrimeDensity.band_asymptotic {B : ℕ → Prop} {d : ℝ} (h : PrimeDensity B d)
    (hd : 0 < d) :
    (fun y : ℝ => ((band B y).card : ℝ)) ~[atTop] (fun y => d * y / (2 * log y)) := by
  obtain ⟨f, hf, he⟩ := (h.count_asymptotic hd).exists_eq_mul
  have hh : Tendsto (fun y : ℝ => y / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hratio : Tendsto (fun y : ℝ => log y / log (y/2)) atTop (𝓝 1) := by
    have h0 := (Real.tendsto_log_atTop.comp hh).inv_tendsto_atTop.const_mul (log 2)
    have h1 := h0.const_add 1
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with y hy
    have hpos := Real.log_pos (by linarith : 1 < y/2)
    change 1 + log 2 * (log (y / 2))⁻¹ = log y / log (y / 2)
    field_simp
    rw [log_div (by linarith) (by norm_num)]
    ring
  refine isEquivalent_iff_exists_eq_mul.mpr
    ⟨fun y => 2 * f y - f (y / 2) * (log y / log (y / 2)), ?_, ?_⟩
  · have ht := (hf.const_mul 2).sub ((hf.comp hh).mul hratio)
    norm_num at ht
    exact ht
  · filter_upwards [he, hh.eventually he, eventually_gt_atTop (2 : ℝ)] with y hy hy' hy₂
    rw [band_card_eq_sub B (by linarith), hy, hy']
    simp only [Pi.mul_apply]
    have hpos := Real.log_pos (by linarith : 1 < y)
    have hpos' := Real.log_pos (by linarith : 1 < y/2)
    field_simp

end Intersective
