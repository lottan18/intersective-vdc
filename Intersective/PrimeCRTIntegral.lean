import Intersective.PrimeCRTAbel
import Intersective.PrimeAnalytic

/-! # Appendix B. The smoothed main term

Integrate the twisted exponential on [1,N] and retain both endpoints.
For H = ⌊N/(log N)²⌋ the upper endpoint costs at most one, as does
replacing exp(−1/H) by one at the lower endpoint.
-/

noncomputable section
open Finset Real Filter
open scoped Classical
namespace Intersective.Shifted

private theorem twist_hasDerivAt (η t : ℝ) :
    HasDerivAt (fun x => quasiPhase (η*x))
      (quasiPhase (η*t) * (2 * (Real.pi : ℂ) * Complex.I * η)) t := by
  have h := ((((hasDerivAt_id' t).const_mul η).const_mul (2 * Real.pi)).ofReal_comp.mul_const
    Complex.I).cexp
  unfold quasiPhase
  simpa only [mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_right_comm
    (2 * (Real.pi : ℂ)) (η : ℂ) Complex.I] using h

private theorem main_hasDerivAt {H : ℝ} (hH : 0 < H) (η t : ℝ) :
    HasDerivAt (fun x => damping H η x * quasiPhase (η*x) * (-integral H η))
      (damping H η t * quasiPhase (η*t)) t := by
  have hz : (1 - 2 * (Real.pi : ℂ) * Complex.I * H * η) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hH' : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  have he :
      (damping' H η t * quasiPhase (η*t) +
        damping H η t * (quasiPhase (η*t) * (2 * (Real.pi : ℂ) * Complex.I * η))) *
          (-integral H η) = damping H η t * quasiPhase (η*t) := by
    rw [damping', integral, ← neg_div, ← mul_div_assoc, div_eq_iff hz]
    field_simp [hH']
    ring
  rw [← he]
  exact ((damping_hasDerivAt H η t).mul (twist_hasDerivAt η t)).mul_const _

theorem dampedIntegral_eq {H : ℝ} (hH : 0 < H) (η N : ℝ) :
    dampedIntegral H η N = (exp (-1/H) : ℂ) * integral H η -
      damping H η N * quasiPhase (η*N) * integral H η := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => damping H η x * quasiPhase (η*x) * (-integral H η))
    (a := (1 : ℝ)) (b := N)
    (fun x _ => main_hasDerivAt hH η x)
    (((damping_continuous H η).mul (phase_continuous η)).intervalIntegrable _ _)
  have h₁ : damping H η 1 * quasiPhase (η * 1) = (exp (-1/H) : ℂ) := by
    rw [damping, mul_assoc, ← quasiPhase_add, mul_one, neg_add_cancel, quasiPhase_zero, mul_one]
  rw [dampedIntegral, h, h₁]
  ring

theorem dampedIntegral_error {H : ℝ} (hH : 0 < H) (η N : ℝ) :
    ‖dampedIntegral H η N - integral H η‖ ≤ 1 + H * exp (-N/H) := by
  have h₁ : |exp (-1/H) - 1| ≤ 1/H := by
    have hu : exp (-1/H) ≤ 1 :=
      exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(1/H))]
  rw [dampedIntegral_eq hH, sub_right_comm, ← sub_one_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, norm_mul, norm_mul, norm_quasiPhase, mul_one, damping_norm]
  apply add_le_add
  · apply (mul_le_mul h₁ (integral_le hH.le η) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (one_div_mul_cancel hH.ne')
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (integral_le hH.le η) (exp_pos _).le

theorem height_exp_tail_le {N : ℕ} (hN : 0 < (N:ℝ))
    (hH : 0 < height N) (hlog : 1 ≤ log N) :
    height N * exp (-(N:ℝ)/height N) ≤ 1 := by
  have hl : 0 < log N := by linarith
  have h₁ : height N * log N ^ 2 ≤ N :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity : 0 ≤ (N:ℝ) / log N ^ 2))
  have h₂ := mul_le_mul_of_nonneg_left (show log N ≤ log N ^ 2 by nlinarith) hH.le
  have h₃ : log N ≤ (N:ℝ) / height N := by rw [le_div_iff₀ hH, mul_comm]; exact h₂.trans h₁
  have h₄ : height N ≤ (N:ℝ) :=
    (le_mul_of_one_le_right hH.le hlog).trans (h₂.trans h₁)
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
  exact h₄.trans (by simpa only [Real.exp_log hN] using Real.exp_le_exp.mpr h₃)

theorem dampedIntegral_height_error {N : ℕ} (hN : 0 < (N:ℝ))
    (hH : 0 < height N) (hlog : 1 ≤ log N) (η : ℝ) :
    ‖dampedIntegral (height N) η N - integral (height N) η‖ ≤ 2 := by
  apply (dampedIntegral_error hH η N).trans
  linarith [height_exp_tail_le hN hH hlog]

end Intersective.Shifted
