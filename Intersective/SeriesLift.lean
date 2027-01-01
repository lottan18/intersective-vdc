import Intersective.SeriesExpansion
import Intersective.Symmetry
import Intersective.Opposite
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Constructing the series of the introduction and Section 7

The formal implicit equation is solved in the ideal (t) of the series ring.
The derivative required to be a unit is the coefficient multiplying each
successive unknown coefficient.  In particular this argument works over the
p-adic integers themselves, without passing to their field of fractions.
-/

noncomputable section
open Polynomial
namespace Intersective

namespace SeriesExpansion
variable {R : Type*} [CommRing R] {h : ℤ[X]}

/-- Lift a simple zero u of P modulo t to a solution of P(U)+tQ(U)=0. -/
lemma implicitSeries {P : R[X]} {u : R} (hz : P.eval u = 0)
    (hd : IsUnit (P.derivative.eval u)) (Q : (PowerSeries R)[X]) :
    ∃ U : PowerSeries R, PowerSeries.constantCoeff U = u ∧
      aeval U P + PowerSeries.X * Q.eval U = 0 := by
  let I : Ideal (PowerSeries R) := Ideal.span {PowerSeries.X}
  let F := P.map PowerSeries.C + C PowerSeries.X * Q
  have h₁ : F.eval (PowerSeries.C u) ∈ I := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp only [F, eval_add, eval_mul, eval_C, eval_map_apply, hz, map_zero, map_add,
      map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero]
  have h₂ : IsUnit (F.derivative.eval (PowerSeries.C u)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa only [F, map_add, derivative_C_mul, derivative_map, eval_add, eval_mul, eval_C,
      eval_map_apply, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      zero_mul, add_zero] using hd
  obtain ⟨U,hU,hu⟩ := HenselianRing.exists_isRoot h₁ (h₂.map _)
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
    PowerSeries.constantCoeff_C, sub_eq_zero] at hu
  refine ⟨U,hu,?_⟩
  change eval U (P.map PowerSeries.C + C PowerSeries.X * Q) = 0 at hU
  rw [eval_add, eval_mul, eval_C] at hU
  rw [← eval_map_algebraMap]
  exact hU

/-- The inverse of H(X)=X+X²R(aX), evaluated at t. -/
lemma inverseSeries (P : R[X]) (a : R) :
    ∃ U : PowerSeries R, PowerSeries.constantCoeff U = 0 ∧
      U + U^2 * aeval (PowerSeries.C a * U) P = PowerSeries.X := by
  let H := X + X^2 * P.comp (C a * X)
  have hz : H.eval 0 = 0 := by simp [H]
  have hd : IsUnit (H.derivative.eval 0) := by
    simp [H, derivative_mul]
  obtain ⟨U,hU,he⟩ := implicitSeries hz hd (-1)
  refine ⟨U,hU,?_⟩
  rw [eval_neg, eval_one, mul_neg, mul_one, ← sub_eq_add_neg, sub_eq_zero] at he
  dsimp only [H] at he
  rw [← eval_map_algebraMap, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_comp,
    Polynomial.map_mul, map_C, map_X, eval_add, eval_mul, eval_pow, eval_X, eval_comp,
    eval_mul, eval_C, eval_X, eval_map_algebraMap] at he
  exact he

lemma rescale_constant (a b : R) :
    PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split
  · subst n; simp
  · simp

/-- The scaling in the introduction clears the denominators of the inverse
even when a = h'(z) is divisible by p. -/
lemma simplePath {z : R} (hz : aeval z h = 0) :
    ∃ U : PowerSeries R, PowerSeries.constantCoeff U = 0 ∧
      aeval (PowerSeries.C z + PowerSeries.C (aeval z h.derivative) * U) h =
        PowerSeries.C (aeval z h.derivative)^2 * PowerSeries.X := by
  let a := aeval z h.derivative
  obtain ⟨P,hP⟩ := exists_mul_sq_add_linear_part_eq_eval_add
    (h.map (algebraMap ℤ R[X])) (C z) X
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap,
      eval_map_algebraMap, aeval_hom C z h, aeval_hom C z h.derivative, hz,
      map_zero, add_zero] at hP
  obtain ⟨U,hU,he⟩ := inverseSeries P a
  refine ⟨U,hU,?_⟩
  rw [translate, ← hP, map_add, map_mul, map_pow, map_mul, aeval_C, aeval_X]
  change _ * (PowerSeries.C a * U)^2 + PowerSeries.C a * (PowerSeries.C a * U) =
    PowerSeries.C a ^ 2 * _
  rw [← he]
  ring

end SeriesExpansion

open SeriesExpansion
variable {p : ℕ} [Fact p.Prime] {h : ℤ[X]}

/-- At a simple p-adic root the two paths are z + aU(t) and z + aU(−t). -/
theorem seriesSymmetricAt_of_simple_root {z : ℤ_[p]} (hz : aeval z h = 0)
    (hd : aeval z h.derivative ≠ 0) : SeriesSymmetricAt h p := by
  obtain ⟨U,hU,he⟩ := simplePath hz
  let a := aeval z h.derivative
  let f := PowerSeries.C z + PowerSeries.C a * U
  let σ := PowerSeries.rescale (-1 : ℤ_[p])
  have hf : PowerSeries.constantCoeff f = z := by simp [f,hU]
  have hg : PowerSeries.constantCoeff (σ f) = z := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale,
        PowerSeries.coeff_zero_eq_constantCoeff, hf, pow_zero, one_mul]
  refine ⟨f,σ f,by rw [hf,hz],by rw [hg,hz],?_,?_⟩
  · rw [aeval_hom,show aeval f h = _ from he, map_mul, map_pow, rescale_constant,
      PowerSeries.rescale_X]
    simp
  · rw [show aeval f h = _ from he]
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ PowerSeries.C_injective).mpr hd))
      PowerSeries.X_ne_zero

/-- Every squarefree intersective polynomial satisfies the strong form of (1.2). -/
theorem squarefree_series_strong (hi : Counting.IsIntersective h)
    (hs : Counting.IsSimple h) : SeriesStrongSymmetry h := by
  intro p hp
  obtain ⟨z,hz⟩ := Counting.padic_root hi p
  exact seriesSymmetricAt_of_simple_root hz (simple_derivative hs hz)

end Intersective
