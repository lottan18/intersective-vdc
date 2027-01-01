import Intersective.PairedLocalPairs
import Intersective.PairedLocalWeil

/-! # The one possibly exceptional average in (7.11) -/

noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Intersective.Paired
variable {p : ℕ} [hp : Fact p.Prime] {h : ℤ[X]}

/-- At the transition the character sees just the leading digit. -/
theorem leading_digit (d : ℕ) (x : ℤ_[p]) :
    ZMod.stdAddChar (PadicInt.toZModPow (d+1) ((p : ℤ_[p])^d * x)) =
      ZMod.stdAddChar (PadicInt.toZMod x) := by
  let t : ℤ := (PadicInt.toZMod x).val
  have ht : PadicInt.toZMod x = (t : ZMod p) := by simp [t]
  have hd : (p:ℤ_[p]) ∣ x - t := by
    rw [← PadicInt.norm_lt_one_iff_dvd, ← reduction_zero_iff, map_sub, map_intCast, ht,
      sub_self]
  have he : PadicInt.toZModPow (d+1) ((p : ℤ_[p])^d * x) =
      (((p:ℤ)^d * t : ℤ) : ZMod (p^(d+1))) := by
    rw [← map_intCast (PadicInt.toZModPow (p := p) (d+1)), ← sub_eq_zero, ← map_sub,
      ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton,
      Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← mul_sub, pow_succ]
    exact mul_dvd_mul_left _ hd
  rw [he, ht, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [pow_succ]
  have hp0 : (p:ℂ) ≠ 0 := NeZero.ne _
  field_simp

theorem monomial_estimate {d k : ℕ} (hk : d ≤ k^2) :
    (((d:ℝ)-1) * Real.sqrt p + 1) / ((p:ℝ)-1) ≤ 2 * (k:ℝ)^2 / Real.sqrt p := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hs : 1 ≤ Real.sqrt p := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ p by linarith)
  have hk' : (d:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hk
  have h1 : ((d:ℝ)-1) * Real.sqrt p + 1 ≤ (k:ℝ)^2 * Real.sqrt p := by
    nlinarith [mul_le_mul_of_nonneg_right hk' (Real.sqrt_nonneg p)]
  apply (div_le_div_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ p-1)).trans
  rw [div_le_div_iff₀ (by linarith) (by positivity), mul_assoc, Real.mul_self_sqrt hp0.le]
  nlinarith [mul_le_mul_of_nonneg_left hp2 (sq_nonneg (k:ℝ))]

namespace Perturbation
variable (D : Perturbation h p)

theorem degree_pos : 0 < D.k * D.l := Nat.mul_pos (mem_Icc.mp D.hk).1 (mem_Icc.mp D.hl).1

theorem degree_le : D.k * D.l ≤ h.natDegree^2 := by
  rw [sq]
  exact Nat.mul_le_mul (mem_Icc.mp D.hk).2 (mem_Icc.mp D.hl).2

theorem threshold_succ (n : ℕ) : D.threshold (n+1) = D.threshold n + D.k*D.l := by
  unfold threshold
  ring

/-- Equation (7.6) gives the monomial phase when m is one above the
threshold. The numerator is the reduction of a times the unit part of c. -/
theorem at_transition {n a m : ℕ} (hn : 0 < n + D.e) (ha : IsUnit (a : ℤ_[p]))
    (hl : h.natDegree < p) (hm : m = D.threshold n + 1) :
    ∃ b : ZMod p, b ≠ 0 ∧
      ∀ t : (ZMod p)ˣ, completeSum (D.left n t) a m =
        (p:ℂ)^m * ZMod.stdAddChar (b * (t:ZMod p)^(D.k*D.l)) := by
  obtain ⟨u,hu,he⟩ := D.hc
  refine ⟨PadicInt.toZMod ((a:ℤ_[p])*u), residue_ne_zero_iff_unit.mpr (ha.mul hu), ?_⟩
  intro t
  have hlin := (D.pair n hn _ (unit_lift t)).left
  rw [D.hs' hl] at hlin
  have hval : (a : ℤ_[p]) * (D.c * ((p:ℤ_[p])^(n+D.e) * liftUnit t)^(D.k*D.l)) =
      (p:ℤ_[p])^(D.threshold n) * ((a*u) * liftUnit t ^ (D.k*D.l)) := by
    rw [he,mul_pow,← pow_mul,threshold,pow_add]
    ring
  rw [left, progression_sum hlin ha, ite_eq_left
    (show m ≤ D.d + (n+D.e)*(D.k*D.l) + 1 from hm.le), hval, hm, leading_digit,
    map_mul, map_pow, reduce_liftUnit]

theorem transition_bound {n a m : ℕ} (hn : 0 < n + D.e) (ha : IsUnit (a : ℤ_[p]))
    (hl : h.natDegree < p) (hm : m = D.threshold n + 1) :
    ‖(D.column n).average h p a m‖ ≤
      ((((D.k*D.l : ℕ) : ℝ)-1) * Real.sqrt p + 1) / ((p:ℝ)-1) * (p:ℝ)^m := by
  obtain ⟨b,hb,he⟩ := D.at_transition hn ha hl hm
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  refine (D.norm_le hn ha m).trans ?_
  simp only [total, he, ← mul_sum, norm_mul, norm_pow, Complex.norm_natCast]
  rw [mul_comm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (monomial_units hb D.degree_pos) (sub_nonneg.mpr hp1.le))
    (by positivity)

/-- The transition estimate also covers the case where the average
has already vanished. -/
theorem after_threshold {n a m : ℕ} (hn : 0 < n + D.e) (ha : IsUnit (a : ℤ_[p]))
    (hl : h.natDegree < p) (hm : D.threshold n < m) :
    ‖(D.column n).average h p a m‖ ≤ (2*(h.natDegree:ℝ)^2 / Real.sqrt p) * (p:ℝ)^m := by
  by_cases he : m = D.threshold n + 1
  · exact (D.transition_bound hn ha hl he).trans
      (mul_le_mul_of_nonneg_right (monomial_estimate D.degree_le) (by positivity))
  rw [D.vanish hn ha (by rw [D.hs' hl]; omega), norm_zero]
  positivity

end Perturbation
end Intersective.Paired
