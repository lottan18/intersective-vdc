import Intersective.QuasiMinorDefs
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Appendix A. Dirichlet approximation on one progression

Approximate the leading coefficient after the substitution n = r + vm.
If the new denominator R has Rv^k ≤ Y, reducing the fraction with
denominator aₖRv^k puts θ back on a major arc.
-/

noncomputable section
open Polynomial

namespace Intersective.QuasiMinor

theorem dirichlet (t : ℝ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ (B : ℤ) (R : ℕ), 1 ≤ R ∧ B.natAbs.Coprime R ∧ (R:ℝ) ≤ L ∧
      |t - (B:ℝ)/(R:ℝ)| ≤ 1/(L*R) := by
  obtain ⟨u,hu,hden⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le t (Nat.floor_pos.mpr hL)
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hu' : (0:ℝ) < u.den := Nat.cast_pos.mpr u.pos
  refine ⟨u.num, u.den, u.pos, u.reduced,
    (Nat.cast_le.mpr hden).trans (Nat.floor_le hl.le), ?_⟩
  rw [← Rat.cast_def]
  exact hu.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one L).le hu'.le))

theorem major_of_unreduced (h : ℤ[X]) {X θ : ℝ} (hX : 0 ≤ X)
    (B D : ℤ) (hD : 0 < D)
    (hden : (D:ℝ) ≤ (h.leadingCoeff:ℝ) * X^(2/3:ℝ))
    (hap : |(D:ℝ)*θ - B| * X^h.natDegree ≤ X^(2/3:ℝ)) :
    quasiMajorArc h X θ := by
  let u := (B:ℚ) / (D:ℚ)
  have hd : (u.den:ℤ) ≤ D := by
    apply Int.le_of_dvd hD
    unfold u
    rw [Rat.intCast_div_eq_divInt]
    exact Rat.den_dvd B D
  have hd' : (u.den:ℝ) ≤ (D:ℝ) := by exact_mod_cast hd
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  refine ⟨u.num, u.den, u.pos, u.reduced, hd'.trans hden, ?_⟩
  rw [← Rat.cast_def]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd'
    (abs_nonneg _)) (by positivity : 0 ≤ X^h.natDegree)).trans ?_
  have hu : (u:ℝ) = (B:ℝ)/(D:ℝ) := by simp [u]
  rw [hu, ← abs_of_pos hD', ← abs_mul, abs_of_pos hD', mul_sub, mul_div_cancel₀ _ hD'.ne']
  exact hap

theorem minor_approx (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff)
    {X θ : ℝ} (hX : 2 ≤ X) {v : ℕ} (hv : 0 < v) (hm : ¬quasiMajorArc h X θ) :
    ∃ (B : ℤ) (R : ℕ), 1 ≤ R ∧ B.natAbs.Coprime R ∧
      (R:ℝ) ≤ X^h.natDegree / X^(2/3:ℝ) ∧
      X^(2/3:ℝ) < (R:ℝ) * (v:ℝ)^h.natDegree ∧
      |(h.leadingCoeff:ℝ) * (v:ℝ)^h.natDegree * θ - B/(R:ℝ)| ≤ 1/(R:ℝ)^2 := by
  let k := h.natDegree
  let Y := X^(2/3:ℝ)
  let L := X^k/Y
  let z := (h.leadingCoeff:ℝ) * (v:ℝ)^k * θ
  have hx : 0 < X := by linarith
  have hx' : 1 ≤ X := by linarith
  have hy : 0 < Y := by unfold Y; positivity
  have hl : 1 ≤ L := (one_le_div hy).mpr
    ((Real.rpow_le_self_of_one_le hx' (by norm_num : (2/3:ℝ) ≤ 1)).trans
      (le_self_pow₀ hx' (show k ≠ 0 by unfold k; omega)))
  obtain ⟨B,R,hR,hcop,hRL,hap⟩ := dirichlet z hl
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
  refine ⟨B,R,hR,hcop,hRL,?_,hap.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
  · by_contra! hbad
    apply hm
    let D := h.leadingCoeff * (R:ℤ) * (v:ℤ)^k
    have hD : 0 < D := by unfold D; positivity
    have hDc : (D:ℝ) = (h.leadingCoeff:ℝ) * (R:ℝ) * (v:ℝ)^k := by unfold D; push_cast; rfl
    apply major_of_unreduced h hx.le B D hD
    · rw [hDc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbad (by positivity)
    · have he : (D:ℝ) * θ - B = (R:ℝ) * (z - B/(R:ℝ)) := by
        rw [hDc, mul_sub, mul_div_cancel₀ _ hr.ne']
        unfold z
        ring
      rw [he, abs_mul, abs_of_pos hr]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hap hr.le)
        (by positivity : 0 ≤ X^h.natDegree)).trans_eq ?_
      change (R:ℝ) * (1 / ((X^k/Y) * (R:ℝ))) * X^k = Y
      field_simp
  · rw [sq]
    exact mul_le_mul_of_nonneg_right hRL hr.le

end Intersective.QuasiMinor
