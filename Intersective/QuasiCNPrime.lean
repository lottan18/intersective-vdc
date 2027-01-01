import Intersective.QuasiCNAffine
import Intersective.QuasiCNStep

/-! # The elementary prime estimate and the prime-power conclusion

Averaging over affine changes of variable gives the exponent 1−1/k
at a prime. The prime-power induction retains the same exponent.
-/
noncomputable section
open Finset Polynomial
namespace Intersective.CN

variable {k p : ℕ} [Fact p.Prime]

private theorem linear_sum_zero {f : (ZMod p)[X]} (hd : 0 < f.natDegree)
    (hl : f.natDegree ≤ 1) : fieldSum f = 0 := by
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hl
  have ha : a ≠ 0 := by rintro rfl; simp at hd
  let E := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  have h : fieldSum (C a * X + C b) = ∑ x : ZMod p, ZMod.stdAddChar x :=
    Fintype.sum_equiv E _ _ fun x => by simp [E]
  rw [h]
  apply AddChar.sum_eq_zero_of_ne_one
  intro he
  apply one_ne_zero (α := ZMod p)
  apply ZMod.injective_stdAddChar
  rw [he]
  simp

private theorem degree_bound (hk : 2 ≤ k) : 2 * (k:ℝ) * (k:ℝ)^k ≤ (k:ℝ)^(2*k) := by
  have hk2 : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have h : 2 * (k:ℝ) ≤ (k:ℝ)^k :=
    (show 2 * (k:ℝ) ≤ (k:ℝ)^2 by nlinarith).trans (pow_le_pow_right₀ (by linarith) hk)
  rw [two_mul k, pow_add]
  exact mul_le_mul_of_nonneg_right h (by positivity)

omit [Fact p.Prime] in
private theorem power_identity (hk : 0 < k) (hp : 0 < (p:ℝ)) :
    (p:ℝ)^2 * ((p:ℝ)^(1 - 1/(k:ℝ)))^(2*k) = (p:ℝ)^(2*k) := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast _ 2,
    ← Real.rpow_add hp, ← Real.rpow_natCast _ (2*k)]
  congr 1
  push_cast
  field_simp
  ring

/-- Elementary prime bound for all nonconstant polynomials of degree at most k. -/
theorem fieldSum_bound {f : (ZMod p)[X]} (hd : 0 < f.natDegree) (hk : f.natDegree ≤ k) :
    ‖fieldSum f‖ ≤ (k:ℝ) * (p:ℝ)^(1 - 1/(k:ℝ)) := by
  have hk0 : 0 < k := hd.trans_le hk
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  rcases le_or_gt p k with hpk | hpk
  · have hkle : (1:ℝ) ≤ k := by exact_mod_cast hk0
    have hr := Real.one_le_rpow (by linarith : (1:ℝ) ≤ p)
      (sub_nonneg.mpr (div_le_one_of_le₀ hkle (by positivity)))
    exact (norm_sum_le _ _).trans ((show (∑ x : ZMod p, ‖ZMod.stdAddChar (f.eval x)‖) ≤
      (k:ℝ) by simpa [AddChar.norm_apply] using hpk).trans
      (le_mul_of_one_le_right (by positivity) hr))
  rcases le_or_gt f.natDegree 1 with h1 | h2
  · rw [linear_sum_zero hd h1, norm_zero]
    positivity
  have hm := fieldSum_moment h2 hk hpk
  have hk2 : 2 ≤ k := by omega
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity)
    (show 2*k ≠ 0 by omega)).mp
  apply (mul_le_mul_iff_right₀ (show 0 < (p:ℝ)^2 by positivity)).mp
  calc
    _ ≤ 2 * (((p:ℝ)-1)*p*‖fieldSum f‖^(2*k)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ 2 * ((k:ℝ) * ((k:ℝ)^k * (p:ℝ)^(2*k))) := by gcongr
    _ = 2 * (k:ℝ) * (k:ℝ)^k * (p:ℝ)^(2*k) := by ring
    _ ≤ (k:ℝ)^(2*k) * (p:ℝ)^(2*k) :=
      mul_le_mul_of_nonneg_right (degree_bound hk2) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_left_comm ((p:ℝ)^2), power_identity hk0 hp0]

/-- Identifying the finite exponential sum with the additive character on Z/qZ. -/
theorem polyExpSum_eq (q : ℕ) [NeZero q] (f : ℤ[X]) :
    polyExpSum q f =
      ∑ x : ZMod q, ZMod.stdAddChar ((f.map (Int.castRingHom (ZMod q))).eval x) := by
  have hbij : Function.Bijective (fun x : Fin q => (x.val : ZMod q)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy => ?_, by simp⟩
    have h1 : x.val % q = y.val % q := by simpa [ZMod.natCast_eq_natCast_iff'] using hxy
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h1)
  refine Fintype.sum_bijective _ hbij _ _ fun x => ?_
  rw [CircleMethod.stdExp_div_eq_stdAddChar, eval_map,
    ← Int.cast_natCast (R := ZMod q), eval₂_at_intCast, Int.coe_castRingHom]
  simp

theorem norm_polyExpSum_prime_le (f : ℤ[X]) (hf : IsPrimPolyUpTo k p f) :
    ‖polyExpSum p f‖ ≤ max 1 (derivDegMod p f : ℝ) * max ((k : ℝ) + 1) ((k : ℝ) ^ 3) *
      (p : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  let g := f.map (Int.castRingHom (ZMod p))
  have hdeg : g.natDegree ≤ k := natDegree_map_le.trans hf.1
  have hd : 0 < g.natDegree := by
    obtain ⟨j,hj,hne⟩ := hf.2.2
    have hc : g.coeff j ≠ 0 := by
      rw [show g = _ from rfl, coeff_map, Int.coe_castRingHom]
      exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hne
    exact (mem_Icc.mp hj).1.trans (le_natDegree_of_ne_zero hc)
  rw [polyExpSum_eq]
  refine (fieldSum_bound hd hdeg).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact ((show (k:ℝ) ≤ k+1 by linarith).trans (le_max_left _ _)).trans
    (le_mul_of_one_le_left (by positivity) (le_max_left _ _))

/-- The integer-coefficient prime power estimate with a constant depending on k alone. -/
theorem norm_polyExpSum_prime_pow_le (hk : 1 ≤ k) {l : ℕ} (hl : 1 ≤ l)
    {f : ℤ[X]} (hf : IsPrimPolyUpTo k p f) :
    ‖polyExpSum (p ^ l) f‖ ≤
      ((k : ℝ) * max ((k : ℝ) + 1) ((k : ℝ) ^ 3)) *
        ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  have hp : p.Prime := Fact.out
  have h := norm_polyExpSum_prime_pow_le_ind hk hp norm_polyExpSum_prime_le l hl f hf
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (max_le ?_ ?_) (by positivity)) (by positivity))
  · exact_mod_cast hk
  · exact_mod_cast (derivDegMod_le_pred hp hf).trans (Nat.sub_le _ _)

end Intersective.CN
