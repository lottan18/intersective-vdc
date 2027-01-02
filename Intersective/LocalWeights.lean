import Intersective.LocalGauss
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! # The square case. Fourier inversion at a prime congruent to three modulo four

We prescribe the transform first, invert it using the signed quadratic Gauss sum,
then check nonnegativity throughout the sector.
-/

noncomputable section
open Finset Complex
namespace Intersective

variable (p : ℕ) [Fact p.Prime]

/-- The Fourier coefficients prescribed by the square frequencies and their negatives. -/
def wtFourier (s t : ℝ) (u : ZMod p) : ℂ :=
  ((Real.exp (-s) * Real.cos t : ℝ) : ℂ) +
    (if u = 0 then 1 - ((Real.exp (-s) * Real.cos t : ℝ) : ℂ) else 0) -
    I * ((Real.exp (-s) * Real.sin t : ℝ) : ℂ) * (quadraticChar (ZMod p) u : ℂ)

/-- The real formula for the square weights obtained by Fourier inversion. -/
def wt (s t : ℝ) (a : ZMod p) : ℝ :=
  (if a = 0 then Real.exp (-s) * Real.cos t else 0) +
    (1 - Real.exp (-s) * Real.cos t) / p -
    Real.exp (-s) * Real.sin t / Real.sqrt p * (quadraticChar (ZMod p) a : ℝ)

/-- The original real-time walk. -/
theorem wt_real (s : ℝ) (a : ZMod p) :
    wt p s 0 a = (if a = 0 then Real.exp (-s) else 0) + (1 - Real.exp (-s)) / p := by
  simp [wt]

private theorem char_odd (hp : p % 4 = 3) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

theorem quadraticChar_minus_one (hp : p % 4 = 3) : quadraticChar (ZMod p) (-1) = -1 := by
  rw [quadraticChar_neg_one (char_odd p hp), ZMod.card, ZMod.χ₄_nat_three_mod_four hp]

private theorem gauss_one (hp : p % 4 = 3) :
    ∑ u : ZMod p, (quadraticChar (ZMod p) u : ℂ) * ZMod.stdAddChar u =
      I * (Real.sqrt p : ℂ) := by
  have h := ZMod.quadGaussSum_one_of_odd_eq_I_pow (m := p) (Nat.odd_iff.mpr (by omega))
  rw [ZMod.quadGaussSum_eq_sum_stdAddChar, show (p - 1) / 2 % 2 = 1 by omega, pow_one] at h
  simp only [Int.cast_one, one_mul] at h
  have hs := AddChar.sum_mulShift (1 : ZMod p) (ZMod.isPrimitive_stdAddChar p)
  simp only [mul_one, one_ne_zero, ite_false, Nat.cast_zero] at hs
  rw [← h, ← Finset.sum_fiberwise' univ (fun x : ZMod p => x ^ 2) ZMod.stdAddChar]
  calc
    _ = ∑ u : ZMod p, ((quadraticChar (ZMod p) u : ℂ) + 1) * ZMod.stdAddChar u := by
      simp only [add_mul, one_mul, sum_add_distrib, hs, add_zero]
    _ = _ := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_const, nsmul_eq_mul]
      congr 1
      have hc := quadraticChar_card_sqrts (char_odd p hp) u
      rw [Set.toFinset_ofPred] at hc
      exact_mod_cast hc.symm

/-- The signed Gauss sum at frequency -a, including the zero frequency. -/
theorem wt_gauss (hp : p % 4 = 3) (a : ZMod p) :
    ∑ u : ZMod p, (quadraticChar (ZMod p) u : ℂ) * ZMod.stdAddChar (u * -a) =
      -I * (Real.sqrt p : ℂ) * (quadraticChar (ZMod p) a : ℂ) := by
  by_cases ha : a = 0
  · subst a
    simp only [neg_zero, mul_zero, AddChar.map_zero_eq_one, mul_one, quadraticChar_zero,
      Int.cast_zero]
    exact_mod_cast quadraticChar_sum_zero (char_odd p hp)
  let he := Equiv.mulRight₀ (-a) (neg_ne_zero.mpr ha)
  have hχ (u : ZMod p) :
      quadraticChar (ZMod p) (u * -a) = -(quadraticChar (ZMod p) u * quadraticChar (ZMod p) a) := by
    rw [map_mul, ← neg_one_mul a, map_mul, quadraticChar_minus_one p hp]
    ring
  rw [neg_mul, ← gauss_one p hp, ← Finset.sum_neg_distrib, sum_mul]
  refine Fintype.sum_equiv he _ _ fun u => ?_
  change _ = -((quadraticChar (ZMod p) (u * -a) : ℂ) * ZMod.stdAddChar (u * -a)) * _
  rw [hχ]
  push_cast
  rcases quadraticChar_dichotomy ha with h|h <;> rw [h] <;> push_cast <;> ring

/-- Splitting the inverse transform into the constant term, the exceptional zero
frequency, and the signed Gauss sum gives exactly the real masses above. -/
theorem wt_inversion (hp : p % 4 = 3) (s t : ℝ) (a : ZMod p) :
    ZMod.dft (wtFourier p s t) a = (p : ℂ) * ↑(wt p s t a) := by
  let x := Real.exp (-s) * Real.cos t
  let y := Real.exp (-s) * Real.sin t
  have hs : ∑ u : ZMod p, ZMod.stdAddChar (u * -a) = if a = 0 then (p : ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    simp only [neg_eq_zero, Nat.cast_ite, Nat.cast_zero]
  have h0 : ∑ u : ZMod p, (if u = 0 then 1 - (x : ℂ) else 0) *
      ZMod.stdAddChar (u * -a) = 1 - x := by
    simp [ite_mul, AddChar.map_zero_eq_one]
  calc
    _ = ∑ u : ZMod p, ((x : ℂ) * ZMod.stdAddChar (u * -a) +
          (if u = 0 then 1 - (x : ℂ) else 0) * ZMod.stdAddChar (u * -a) -
          I * y * ((quadraticChar (ZMod p) u : ℂ) * ZMod.stdAddChar (u * -a))) := by
      rw [ZMod.dft_apply]
      refine sum_congr rfl fun u _ => ?_
      simp only [wtFourier, x, y, smul_eq_mul, mul_neg]
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h0, hs, wt_gauss p hp]
      have hp0 : (p : ℂ) ≠ 0 := NeZero.ne _
      have hsq : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
        exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p : 0 ≤ (p : ℝ))
      have hs0 : (Real.sqrt p : ℂ) ≠ 0 := by
        exact fun h => hp0 (by rw [← hsq, h, zero_pow (by decide : 2 ≠ 0)])
      change _ = (p : ℂ) * ↑((if a = 0 then x else 0) + (1 - x) / p -
        y / Real.sqrt p * (quadraticChar (ZMod p) a : ℝ))
      push_cast
      split <;> field_simp <;> ring_nf <;> simp [I_sq, hsq] <;> ring

/-- The inverse Fourier formula in the sign convention used in the manuscript. -/
theorem wt_inverse_sum (hp : p % 4 = 3) (s t : ℝ) (a : ZMod p) :
    (wt p s t a : ℂ) = (p : ℂ)⁻¹ *
      ∑ u : ZMod p, wtFourier p s t u * ZMod.stdAddChar (-(a * u)) := by
  have h := wt_inversion p hp s t a
  rw [ZMod.dft_apply] at h
  rw [← inv_mul_cancel_left₀ (NeZero.ne (p : ℂ)) (wt p s t a : ℂ), ← h]
  refine congrArg ((p : ℂ)⁻¹ * ·) (sum_congr rfl fun u _ => ?_)
  rw [smul_eq_mul, mul_comm u a, mul_comm]

/-- With the positive sign convention of the paper, the transform of the
weights is exactly the prescribed function. -/
theorem wt_fourier (hp : p % 4 = 3) (s t : ℝ) (u : ZMod p) :
    (∑ a : ZMod p, (wt p s t a : ℂ) * ZMod.stdAddChar (u * a)) = wtFourier p s t u := by
  have h := congrFun (ZMod.dft_dft (wtFourier p s t)) (-u)
  rw [ZMod.dft_apply] at h
  simp only [wt_inversion p hp, smul_eq_mul, mul_neg, neg_neg] at h
  apply mul_left_cancel₀ (NeZero.ne (p : ℂ))
  rw [← h, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_comm a u]
  ring

theorem wt_sum (hp : p % 4 = 3) (s t : ℝ) : ∑ a : ZMod p, wt p s t a = 1 := by
  have h := wt_fourier p hp s t 0
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, wtFourier, ite_true,
    quadraticChar_zero, Int.cast_zero, mul_zero, sub_zero, add_sub_cancel] at h
  exact_mod_cast h

theorem wt_square (hp : p % 4 = 3) (s t : ℝ) (n : ℕ) :
    (∑ a : ZMod p, (wt p s t a : ℂ) * ZMod.stdAddChar ((n : ZMod p) ^ 2 * a)) =
      if p ∣ n then 1 else Complex.exp (-((s : ℂ) + (t : ℂ) * Complex.I)) := by
  rw [wt_fourier p hp, wtFourier]
  by_cases hn : p ∣ n
  · rw [(ZMod.natCast_eq_zero_iff n p).mpr hn]
    simp [hn]
  · have hn' := mt (ZMod.natCast_eq_zero_iff n p).mp hn
    rw [ite_eq_right (pow_ne_zero 2 hn'), quadraticChar_sq_one' hn', ite_eq_right hn, neg_add,
      ← neg_mul, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring

/-- For real weights the transform at -u is the conjugate of its value at u. -/
theorem wt_transform_neg (w : ZMod p → ℝ) (u : ZMod p) :
    (∑ a : ZMod p, (w a : ℂ) * ZMod.stdAddChar (-u * a)) =
      starRingEnd ℂ (∑ a : ZMod p, (w a : ℂ) * ZMod.stdAddChar (u * a)) := by
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, neg_mul, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

/-- Consequently the prescribed square frequencies determine all real masses.
Indeed, every nonsquare is the negative of a square when p ≡ 3 (mod 4). -/
theorem wt_unique (hp : p % 4 = 3) (s t : ℝ) (w : ZMod p → ℝ)
    (hw : ∀ n : ℕ, (∑ a : ZMod p, (w a : ℂ) * ZMod.stdAddChar ((n : ZMod p) ^ 2 * a)) =
      if p ∣ n then 1 else Complex.exp (-((s : ℂ) + (t : ℂ) * Complex.I))) :
    w = wt p s t := by
  have hsq (u : ZMod p) (hu : IsSquare u) :
      (∑ a : ZMod p, (w a : ℂ) * ZMod.stdAddChar (u * a)) =
      ∑ a : ZMod p, (wt p s t a : ℂ) * ZMod.stdAddChar (u * a) := by
    obtain ⟨v, rfl⟩ := hu
    simpa only [ZMod.natCast_zmod_val, sq] using
      (hw v.val).trans (wt_square p hp s t v.val).symm
  have hall (u : ZMod p) :
      (∑ a : ZMod p, (w a : ℂ) * ZMod.stdAddChar (u * a)) =
      ∑ a : ZMod p, (wt p s t a : ℂ) * ZMod.stdAddChar (u * a) := by
    by_cases hu : IsSquare u
    · exact hsq u hu
    have hnu : IsSquare (-u) := by
      have hu0 : u ≠ 0 := fun h => hu (h.symm ▸ IsSquare.zero)
      apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hu0)).mp
      rw [← neg_one_mul u, map_mul, quadraticChar_minus_one p hp,
        quadraticChar_neg_one_iff_not_isSquare.mpr hu, neg_one_mul, neg_neg]
    have hc := congrArg (starRingEnd ℂ) (hsq (-u) hnu)
    rw [← wt_transform_neg, ← wt_transform_neg, neg_neg] at hc
    exact hc
  have hdft : ZMod.dft (fun a => (w a : ℂ)) = ZMod.dft (fun a => (wt p s t a : ℂ)) := by
    funext u
    simp only [ZMod.dft_apply, smul_eq_mul]
    simpa only [neg_mul, mul_comm u, mul_comm (ZMod.stdAddChar _)] using hall (-u)
  exact funext fun a => Complex.ofReal_injective (congrFun (ZMod.dft.injective hdft) a)

/-- Away from zero we can clear the positive factor p exp(s). -/
theorem wt_ne_zero_iff (s t : ℝ) (a : ZMod p) (ha : a ≠ 0) :
    0 ≤ wt p s t a ↔ Real.cos t + Real.sqrt p * Real.sin t *
      (quadraticChar (ZMod p) a : ℝ) ≤ Real.exp s := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hs := Real.exp_pos s
  have h : (p : ℝ) * Real.exp s * wt p s t a =
      Real.exp s - (Real.cos t + Real.sqrt p * Real.sin t * (quadraticChar (ZMod p) a : ℝ)) := by
    rw [wt, ite_eq_right ha, Real.exp_neg]
    have hsq := Real.sq_sqrt hp.le
    have hsp := Real.sqrt_pos.mpr hp
    field_simp
    ring_nf
    simp only [hsq]
    ring
  rw [← mul_nonneg_iff_of_pos_left (mul_pos hp hs), h, sub_nonneg]

private theorem wt_nonneg_away (s t : ℝ) (h : Real.cos t +
    Real.sqrt p * |Real.sin t| ≤ Real.exp s) (a : ZMod p) (ha : a ≠ 0) :
    0 ≤ wt p s t a := by
  apply (wt_ne_zero_iff p s t a ha).mpr
  refine le_trans (add_le_add_right ?_ _) h
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rcases quadraticChar_dichotomy ha with hχ|hχ
  · simpa [hχ] using le_abs_self (Real.sin t)
  · simpa [hχ] using neg_le_abs (Real.sin t)

/-- The two signs of the Legendre symbol give the sharp condition for all a ≠ 0. -/
theorem wt_nonneg_away_iff (hp : p % 4 = 3) (s t : ℝ) :
    (∀ a : ZMod p, a ≠ 0 → 0 ≤ wt p s t a) ↔
      Real.cos t + Real.sqrt p * |Real.sin t| ≤ Real.exp s := by
  constructor
  · intro h
    rcases le_total 0 (Real.sin t) with ht|ht
    · have h1 := (wt_ne_zero_iff p s t 1 one_ne_zero).mp (h 1 one_ne_zero)
      simpa [abs_of_nonneg ht] using h1
    · have hn : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have h1 := (wt_ne_zero_iff p s t (-1) hn).mp (h (-1) hn)
      simpa [quadraticChar_minus_one p hp, abs_of_nonpos ht] using h1
  · exact fun h => wt_nonneg_away p s t h

omit [Fact p.Prime] in
/-- The sector guarantees the preceding inequality. -/
theorem wt_sector_bound (s t : ℝ) (hsec : Real.sqrt p * |t| ≤ s) :
    Real.cos t + Real.sqrt p * |Real.sin t| ≤ Real.exp s := by
  calc
    _ ≤ 1 + Real.sqrt p * |t| := add_le_add (Real.cos_le_one _) <|
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.sqrt_nonneg _)
    _ ≤ s + 1 := by linarith
    _ ≤ Real.exp s := Real.add_one_le_exp _

theorem wt_zero (s t : ℝ) :
    wt p s t 0 = (1 + (p - 1 : ℝ) * Real.exp (-s) * Real.cos t) / p := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  simp only [wt, ite_true, quadraticChar_zero, Int.cast_zero, mul_zero, sub_zero]
  field_simp
  ring

/-- The logarithmic estimate for the case of negative cosine. -/
private theorem log_le_sqrt_prime : Real.log p ≤ Real.sqrt p := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h := Real.log_le_sub_one_of_pos (x := Real.sqrt p / 2) (by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hp.le] at h
  linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]

theorem wt_zero_pos (s t : ℝ) (hsec : Real.sqrt p * |t| ≤ s) : 0 < wt p s t 0 := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have h0 : 0 ≤ ((p : ℝ) - 1) * Real.exp (-s) :=
    mul_nonneg (sub_nonneg.mpr hp1) (Real.exp_pos _).le
  rw [wt_zero]
  refine div_pos ?_ hp
  rcases le_or_gt 0 (Real.cos t) with hc | hc
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg h0 hc)
  · have ht : Real.pi / 2 < |t| := by
      by_contra! ht
      exact hc.not_ge (Real.cos_nonneg_of_mem_Icc (abs_le.mp ht))
    have hs : Real.log p < s := calc
      _ ≤ Real.sqrt p := log_le_sqrt_prime p
      _ < Real.sqrt p * |t| := lt_mul_of_one_lt_right (Real.sqrt_pos.mpr hp)
        (by linarith [Real.two_le_pi])
      _ ≤ s := hsec
    have he : ((p : ℝ) - 1) * Real.exp (-s) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos s)]
      linarith [(Real.log_lt_iff_lt_exp hp).mp hs]
    linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) h0]

theorem wt_nonneg (s t : ℝ) (hsec : Real.sqrt p * |t| ≤ s) (a : ZMod p) :
    0 ≤ wt p s t a := by
  by_cases ha : a = 0
  · exact ha.symm ▸ (wt_zero_pos p s t hsec).le
  exact wt_nonneg_away p s t (wt_sector_bound p s t hsec) a ha

end Intersective
