import Intersective.SharpKernel
import Intersective.LocalGeneral

/-! The biased digit law for a single jump of the simultaneous walk. The
factor two compensates for stopping at this level with probability 1/2. -/
noncomputable section
open Finset Complex
namespace Intersective.Sharp

variable {p R : ℕ} [Fact p.Prime]

def tilt (D : DigitSign p R) (z : ℂ) (a : ZMod p) : ℝ :=
  (z.re - 2 * z.im) / p + 2 * z.im * D.wt 0 (Real.pi / 2) a

theorem tilt_nonneg (D : DigitSign p R) (hR : 0 < R) (z : ℂ)
    (hsec : 2 * Real.sqrt ((R : ℝ) * p) * |z.im| ≤ z.re) (a : ZMod p) :
    0 ≤ tilt D z a := by
  have he : tilt D z a = (z.re - 2 * z.im * D.T a) / p := by
    simp [tilt, DigitSign.wt]
    ring
  rw [he]
  refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
  calc
    _ ≤ |2 * z.im * D.T a| := le_abs_self _
    _ = 2 * |D.T a| * |z.im| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (D.T_bound hR a) (by norm_num : (0:ℝ) ≤ 2)) (abs_nonneg _)).trans hsec

theorem tilt_char (D : DigitSign p R) (z : ℂ) (u : ZMod p) (hu : u ≠ 0 → D.φ u = 1) :
    (∑ a : ZMod p, (tilt D z a : ℂ) * ZMod.stdAddChar (u * a)) =
      if u = 0 then (z.re:ℂ) else 2 * ((z.re:ℂ) - z) := by
  have hg : ∑ a : ZMod p, ZMod.stdAddChar (u * a) = if u = 0 then (p:ℂ) else 0 := by
    simp_rw [mul_comm u]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    simp [Nat.cast_ite]
  calc
    _ = (((z.re - 2 * z.im) / p : ℝ) : ℂ) * (∑ a : ZMod p, ZMod.stdAddChar (u * a)) +
        ((2 * z.im : ℝ) : ℂ) * (∑ a : ZMod p, (D.wt 0 (Real.pi / 2) a : ℂ) *
          ZMod.stdAddChar (u * a)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [tilt, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [hg, D.wt_fourier, DigitSign.wtFourier]
      by_cases h : u = 0
      · have hp : (p:ℂ) ≠ 0 := NeZero.ne _
        simp [h, hp]
      · simp [h, hu h]
        apply Complex.ext <;> simp

end Intersective.Sharp
