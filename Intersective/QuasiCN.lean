import Intersective.QuasiCNPrime
import Intersective.QuasiProgression

/-! # Chen–Nechaev in the form used in Section 5

Choose integer lifts of the coefficients after reducing modulo p^m.
The constant term contributes a factor of norm one. A nonconstant unit
coefficient stays primitive on multiplying by the reduced numerator.
-/
noncomputable section
open Finset Polynomial
namespace Intersective
namespace CN

/-- Choose least representatives for the coefficients modulo q. -/
def liftPoly {q : ℕ} (F : (ZMod q)[X]) : ℤ[X] :=
  F.sum fun i c => monomial i (c.val : ℤ)

theorem coeff_liftPoly {q : ℕ} (F : (ZMod q)[X]) (i : ℕ) :
    (liftPoly F).coeff i = ((F.coeff i).val : ℤ) := by
  by_cases hi : i ∈ F.support
  · simp [liftPoly, sum_def, coeff_monomial, Finsupp.single_apply, hi]
  · have hzero : F.coeff i = 0 := notMem_support_iff.mp hi
    simp [liftPoly, sum_def, coeff_monomial, Finsupp.single_apply, hi, hzero]

theorem liftPoly_map {q : ℕ} [NeZero q] (F : (ZMod q)[X]) :
    (liftPoly F).map (Int.castRingHom (ZMod q)) = F := by
  ext i
  simp [coeff_liftPoly]

theorem liftPoly_primitive {k p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {F : (ZMod (p^m))[X]} (hd : F.natDegree ≤ k) (h0 : F.coeff 0 = 0)
    (hu : ∃ i, 0 < i ∧ IsUnit (F.coeff i)) : IsPrimPolyUpTo k p (liftPoly F) := by
  have hp : p.Prime := Fact.out
  refine ⟨?_,by simp [coeff_liftPoly, h0],?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    simp [coeff_liftPoly, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]
  obtain ⟨i,hi,hunit⟩ := hu
  have hval : IsUnit (((F.coeff i).val : ℕ) : ZMod (p^m)) := by
    rwa [ZMod.natCast_zmod_val]
  have hnd := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hm).mp hval
  have hne : F.coeff i ≠ 0 := fun hz => hnd (by simp [hz])
  refine ⟨i,mem_Icc.mpr ⟨hi,(le_natDegree_of_ne_zero hne).trans hd⟩,?_⟩
  rw [coeff_liftPoly]
  exact_mod_cast hnd

end CN

/-- The constant in the prime-power bound is uniform in the prime, the
power, the polynomial up to degree k, and the unit numerator. -/
theorem chenNechaev {k : ℕ} (hk : 1 ≤ k) :
    ChenNechaev k ((k : ℝ) * max ((k:ℝ)+1) ((k:ℝ)^3)) := by
  intro p hp a ha m hm G hG hunit
  let φ := PadicInt.toZModPow (p := p) m
  let F : (ZMod (p^m))[X] := C (φ a) * G.map φ
  let F₀ := F - C (F.coeff 0)
  have hd : F₀.natDegree ≤ k :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      (natDegree_map_le.trans hG)) (by simp))
  have h0 : F₀.coeff 0 = 0 := by simp [F₀]
  have hu : ∃ i, 0 < i ∧ IsUnit (F₀.coeff i) := by
    obtain ⟨i,hi,hui⟩ := hunit
    refine ⟨i,hi,?_⟩
    rw [show F₀ = _ from rfl, coeff_sub, coeff_C_of_ne_zero hi.ne', sub_zero,
      show F = _ from rfl, coeff_C_mul, coeff_map]
    exact (ha.map φ).mul (hui.map φ)
  have hprim := CN.liftPoly_primitive hm hd h0 hu
  have h := CN.norm_polyExpSum_prime_pow_le hk hm hprim
  have heq : completeSum G a m = CN.polyExpSum (p^m) (CN.liftPoly F₀) *
      ZMod.stdAddChar (F.coeff 0) := by
    rw [CN.polyExpSum_eq, CN.liftPoly_map, sum_mul, completeSum]
    refine sum_congr rfl fun x _ => ?_
    rw [← AddChar.map_add_eq_mul]
    simp [F₀, F, φ]
  rw [heq, norm_mul, AddChar.norm_apply, mul_one, Real.rpow_natCast_mul (Nat.cast_nonneg p),
    ← Nat.cast_pow p m]
  exact h

end Intersective
