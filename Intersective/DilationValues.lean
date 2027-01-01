import Intersective.QuasiUpperDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Section 4. Two small complete sums before the dilations take effect -/
noncomputable section
open Polynomial Finset Real
open scoped ComplexConjugate
namespace Intersective.Dilation

private theorem pair {p : ℕ} [NeZero p] (a : ℕ) :
    ZMod.stdAddChar (a:ZMod p) + ZMod.stdAddChar (-(a:ZMod p)) =
      ((2 * cos (2 * π * a / p) : ℝ) : ℂ) := by
  have h : ZMod.stdAddChar (a:ZMod p) =
      Complex.exp (↑(2 * π * a / p) * Complex.I) := by
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
    push_cast
    congr 1
    ring
  rw [AddChar.map_neg_eq_conj,Complex.add_conj,h,Complex.exp_ofReal_mul_I_re]

/-- The four nonzero square phases modulo 5 are 2, -2, -2, 2. -/
theorem five : quasiT (X^2) 0 1 2 5 / 5 = ((-1 / √5 : ℝ) : ℂ) := by
  have h : quasiT (X^2) 0 1 2 5 =
      1 + 2*(ZMod.stdAddChar ((2:ℕ):ZMod 5) + ZMod.stdAddChar (-((2:ℕ):ZMod 5))) := by
    let e := ZMod.finEquiv 5
    unfold quasiT
    rw [← Equiv.sum_comp e.toEquiv,Fin.sum_univ_five]
    simp only [Nat.cast_zero,Nat.cast_one,one_mul,zero_add,map_pow,aeval_X]
    rw [show (↑(2:ℤ):ZMod 5) * e.toEquiv 0 ^ 2 = 0 by decide,
      show (↑(2:ℤ):ZMod 5) * e.toEquiv 1 ^ 2 = ↑(2:ℕ) by decide,
      show (↑(2:ℤ):ZMod 5) * e.toEquiv 2 ^ 2 = -↑(2:ℕ) by decide,
      show (↑(2:ℤ):ZMod 5) * e.toEquiv 3 ^ 2 = -↑(2:ℕ) by decide,
      show (↑(2:ℤ):ZMod 5) * e.toEquiv 4 ^ 2 = ↑(2:ℕ) by decide,
      AddChar.map_zero_eq_one]
    ring
  rw [h,pair,show 2*π*(↑(2:ℕ):ℝ)/↑(5:ℕ) = π - π/5 by push_cast; ring,
    cos_pi_sub,cos_pi_div_five]
  norm_cast
  field_simp
  norm_num [Int.negSucc_eq]
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

/-- The nonzero cubes modulo 7 take the values ±1 three times each. -/
theorem seven : quasiT (X^3) 0 1 3 7 / 7 = (((1 + 6 * cos (6*π/7)) / 7 : ℝ) : ℂ) := by
  have h : quasiT (X^3) 0 1 3 7 =
      1 + 3*(ZMod.stdAddChar ((3:ℕ):ZMod 7) + ZMod.stdAddChar (-((3:ℕ):ZMod 7))) := by
    let e := ZMod.finEquiv 7
    unfold quasiT
    rw [← Equiv.sum_comp e.toEquiv,Fin.sum_univ_seven]
    simp only [Nat.cast_zero,Nat.cast_one,one_mul,zero_add,map_pow,aeval_X]
    rw [show (↑(3:ℤ):ZMod 7) * e.toEquiv 0 ^ 3 = 0 by decide,
      show (↑(3:ℤ):ZMod 7) * e.toEquiv 1 ^ 3 = ↑(3:ℕ) by decide,
      show (↑(3:ℤ):ZMod 7) * e.toEquiv 2 ^ 3 = ↑(3:ℕ) by decide,
      show (↑(3:ℤ):ZMod 7) * e.toEquiv 3 ^ 3 = -↑(3:ℕ) by decide,
      show (↑(3:ℤ):ZMod 7) * e.toEquiv 4 ^ 3 = ↑(3:ℕ) by decide,
      show (↑(3:ℤ):ZMod 7) * e.toEquiv 5 ^ 3 = -↑(3:ℕ) by decide,
      show (↑(3:ℤ):ZMod 7) * e.toEquiv 6 ^ 3 = -↑(3:ℕ) by decide,
      AddChar.map_zero_eq_one]
    ring
  rw [h,pair,show 2*π*(↑(3:ℕ):ℝ)/↑(7:ℕ) = 6*π/7 by push_cast; ring]
  push_cast
  ring

theorem seven_negative : (1 + 6 * cos (6*π/7)) / 7 < 0 := by
  have h := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/7)
    (by linarith [pi_pos] : π/3 ≤ π) (by linarith [pi_pos])
  rw [cos_pi_div_three] at h
  rw [show 6*π/7 = π - π/7 by ring, cos_pi_sub]
  linarith

end Intersective.Dilation
