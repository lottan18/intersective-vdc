import Intersective.PrimeScales
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Appendix B. The main term and the errors from the character expansion -/

noncomputable section
open Filter Finset Real
namespace Intersective.Shifted

@[simp] theorem integral_zero (H : ℝ) : integral H 0 = (H:ℂ) := by simp [integral]

theorem integral_nonneg {H : ℝ} (hH : 0 ≤ H) (η : ℝ) : 0 ≤ (integral H η).re := by
  rw [integral, Complex.div_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,zero_mul,sub_zero,zero_div,add_zero]
  exact div_nonneg (by simpa) (Complex.normSq_nonneg _)

theorem integral_bound {H : ℝ} (hH : 0 ≤ H) (η : ℝ) :
    ‖integral H η‖ ≤ 2 * H / (1+H*|η|) := by
  let z : ℂ := 1 - 2 * (Real.pi : ℂ) * Complex.I * H * η
  have hr : z.re = 1 := by simp [z]
  have hi : |z.im| = 2 * Real.pi * H * |η| := by
    simp [z,abs_mul,abs_of_nonneg hH,abs_of_pos Real.pi_pos]
  have h1 : 1 ≤ ‖z‖ := by simpa [hr] using Complex.abs_re_le_norm z
  have h2 : H*|η| ≤ ‖z‖ := by
    have e := Complex.abs_im_le_norm z
    rw [hi, mul_assoc (2 * Real.pi)] at e
    exact (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three] :
      1 ≤ 2 * Real.pi)).trans e
  change ‖(H:ℂ) / z‖ ≤ _
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hH,
    div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hH]

theorem integral_le {H : ℝ} (hH : 0 ≤ H) (η : ℝ) :
    ‖integral H η‖ ≤ H := by
  rw [integral,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hH]
  refine div_le_self hH ?_
  exact le_trans (by simp) (Complex.abs_re_le_norm _)

theorem small_powers {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ N →
      (6:ℝ)^n.primeFactors.card ≤ height N ^ ε ∧ Real.log n ≤ height N ^ ε := by
  obtain ⟨K,hK,h⟩ := prime_cost (by norm_num : (1:ℝ) ≤ 6) (show 0 < ε/4 by positivity)
  filter_upwards [height_upper zero_lt_one, height_tendsto.eventually
    (absorb (by linarith : ε/2 < ε) K), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop (by positivity : 0 < ε/4)).def zero_lt_one)]
    with N hN ha hl n hn hnN
  have h1 : (N:ℝ)^(ε/4) ≤ height N^(ε/2) := by
    refine (Real.rpow_le_rpow (by positivity) hN (by positivity : 0 ≤ ε/4)).trans_eq ?_
    rw [← Real.rpow_mul (height_nonneg _)]
    ring_nf
  have h2 : (n:ℝ)^(ε/4) ≤ height N^(ε/2) :=
    (Real.rpow_le_rpow (by positivity) hnN (by positivity)).trans h1
  refine ⟨(h n hn).trans ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans ha),?_⟩
  simp only [norm_eq_abs, one_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hl
  exact (Real.log_le_log (by positivity) hnN).trans ((le_abs_self _).trans
    (hl.trans (h1.trans ((le_mul_of_one_le_left
      (Real.rpow_nonneg (height_nonneg _) _) hK).trans ha))))

/-- The bound for each principal coefficient, before summation. -/
theorem principal_estimate {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (a : ℤ) (q d : ℕ), 0 < q → a.natAbs.Coprime q →
      Squarefree d → (q:ℝ) ≤ N → ‖principal a q d‖ ≤ (height N)^ε/q := by
  filter_upwards [small_powers he] with N h a q d hq ha hd hqN
  exact (principal_bound hq ha hd).trans (div_le_div_of_nonneg_right
    (h q hq hqN).1 (by positivity))

/-- The exact multiplier in the error term of the character reduction. -/
def cost (H : ℝ) (d q : ℕ) (η : ℝ) : ℝ :=
  ((d.lcm q : ℕ) : ℝ) / d * (1 + H * |η|)

theorem cost_one {H η : ℝ} {d q : ℕ} (hH : 0 ≤ H) (hd : 0 < d) (hq : 0 < q) :
    1 ≤ cost H d q η := by
  apply one_le_mul_of_one_le_of_one_le
  · rw [one_le_div (by positivity)]
    exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos hd hq) (Nat.dvd_lcm_left d q)
  · exact le_add_of_nonneg_right (by positivity)

end Intersective.Shifted
