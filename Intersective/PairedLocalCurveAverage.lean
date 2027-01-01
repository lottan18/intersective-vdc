import Intersective.Pairs
import Intersective.SeriesCoordinates

/-!
# Appendix F. Application to the pair curve

For each first coordinate there is a point off the curve, since the
polynomial in the second coordinate has positive degree less than p.
This rules out vertical components. We then remove the critical pairs.
-/
noncomputable section
open Polynomial Finset
namespace Intersective
variable {p k : ℕ} [hp : Fact p.Prime] {h : (ZMod p)[X]}

theorem pairCurve_no_vertical (hd : h.derivative ≠ 0) (hlt : h.natDegree < p)
    (x : ZMod p) : ∃ y : ZMod p, MvPolynomial.eval ![x,y] (pairCurve h) ≠ 0 := by
  let F := C (h.eval x) + h
  have hne : F ≠ 0 := by
    intro he
    have hh := congrArg derivative he
    simp [F] at hh
    exact hd hh
  have hdeg : F.natDegree < p :=
    (natDegree_add_le _ _).trans_lt (by simpa using hlt)
  obtain ⟨y,hy⟩ := exists_eval_ne_zero_of_natDegree_lt_card F hne (by
    simpa [Cardinal.mk_fintype, ZMod.card] using hdeg)
  refine ⟨y, ?_⟩
  have he := planeEval_pairCurve h (x,y)
  rw [planeEval,MvPolynomial.aeval_eq_eval] at he
  rw [he]
  simpa [F] using hy

theorem pairAverage_bound_of_components
    (hlarge : 4*k^2 < p) (hd : h.derivative ≠ 0) (hk : h.natDegree ≤ k)
    (hcomponents : ∀ {f : PlanePoly (ZMod p)}, f ≠ 0 → f.totalDegree ≤ k →
      (∀ x : ZMod p, ∃ y : ZMod p, MvPolynomial.eval ![x,y] f ≠ 0) →
      ∀ H : (ZMod p)[X], 1 ≤ H.natDegree → H.natDegree ≤ k →
      ‖∑ x ∈ univ.filter (fun x : Fin 2 → ZMod p => MvPolynomial.eval x f = 0),
        ZMod.stdAddChar (H.eval (x 0))‖ ≤ 3 * (k:ℝ)^2 * Real.sqrt p)
    (a : ZMod p) (ha : a ≠ 0) :
    ‖pairAverage h a‖ ≤ 6 * (k:ℝ)^2 * Real.sqrt p / (pairSet h).card := by
  have hkpos : 1 ≤ h.natDegree := by
    by_contra h0
    obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp (by omega : h.natDegree = 0)
    exact hd derivative_C
  have hkp : k < p := by nlinarith
  let w : ZMod p × ZMod p → ℂ := fun z => ZMod.stdAddChar (a * h.eval z.1)
  have hall : ‖∑ z ∈ allPairs h, w z‖ ≤ 3 * (k:ℝ)^2 * Real.sqrt p := by
    rw [← onCurve_pairCurve, onCurve_coordinates]
    have hmain := hcomponents (pairCurve_ne_zero hd) ((pairCurve_degree h).trans hk)
      (pairCurve_no_vertical hd (hk.trans_lt hkp)) (C a * h)
      (by rwa [natDegree_C_mul ha]) (by rwa [natDegree_C_mul ha])
    simpa only [eval_mul,eval_C,w] using hmain
  have he : ‖∑ z ∈ allPairs h \ pairSet h, w z‖ ≤ 2 * (k:ℝ)^2 := by
    refine (norm_sum_le _ _).trans ?_
    simpa [w, AddChar.norm_apply] using excluded_pairs_real hd hk
  rw [pairAverage,norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  change ‖∑ z ∈ pairSet h, w z‖ ≤ _
  have hs := sum_sdiff (f := w) (pairSet_subset h)
  rw [eq_sub_of_add_eq' hs]
  apply (norm_sub_le _ _).trans
  apply (add_le_add hall he).trans
  have hsqrt : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.out.one_le)
  nlinarith [mul_le_mul_of_nonneg_left hsqrt (sq_nonneg (k:ℝ))]

end Intersective
