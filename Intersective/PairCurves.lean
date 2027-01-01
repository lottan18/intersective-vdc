import Intersective.PairCounts
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Appendix E. Nonconstancy of the phase on the components

The two one-variable polynomials in the last argument have no common
nonconstant divisor. This proves condition (C) of Chalk and Smith.
-/

open Finset Polynomial
noncomputable section
namespace Intersective

abbrev PlanePoly (K : Type) [CommRing K] := MvPolynomial (Fin 2) K

def absolutelyIrreducible {K : Type} [Field K] (f : PlanePoly K) : Prop :=
  Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f)

def planeEval {K : Type} [CommRing K] (f : PlanePoly K) (z : K × K) : K :=
  MvPolynomial.aeval ![z.1, z.2] f

def onCurve {p : ℕ} [Fact p.Prime] (f : PlanePoly (ZMod p)) : Finset (ZMod p × ZMod p) :=
  univ.filter fun z => planeEval f z = 0

def coordPoly {K : Type} [CommRing K] (i : Fin 2) (h : K[X]) : PlanePoly K :=
  Polynomial.aeval (MvPolynomial.X i) h

def pairCurve {K : Type} [CommRing K] (h : K[X]) : PlanePoly K :=
  coordPoly 0 h + coordPoly 1 h

def pairPhase {K : Type} [CommRing K] (h : K[X]) (a : K) : PlanePoly K :=
  MvPolynomial.C a * coordPoly 0 h

section
variable {K : Type} [Field K] {h : K[X]}

private theorem lift_coord {A : Type} [CommRing A] [Algebra K A]
    (x : Fin 2 → A) (i : Fin 2) (h : K[X]) :
    MvPolynomial.aeval x (coordPoly i h) = aeval (x i) h := by
  rw [coordPoly, ← aeval_algHom_apply, MvPolynomial.aeval_X]

theorem planeEval_pairCurve (h : K[X]) (z : K × K) :
    planeEval (pairCurve h) z = h.eval z.1 + h.eval z.2 := by
  rw [planeEval, pairCurve, map_add, lift_coord, lift_coord]
  simp [aeval_def, Algebra.algebraMap_self, eval₂_id]

theorem planeEval_pairPhase (h : K[X]) (a : K) (z : K × K) :
    planeEval (pairPhase h a) z = a * h.eval z.1 := by
  rw [planeEval, pairPhase, map_mul, MvPolynomial.aeval_C, lift_coord]
  simp [aeval_def, Algebra.algebraMap_self, eval₂_id]

theorem coordPoly_degree (i : Fin 2) (h : K[X]) : (coordPoly i h).totalDegree ≤ h.natDegree := by
  unfold coordPoly
  conv_lhs => rw [h.as_sum_range_C_mul_X_pow, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun n hn => ?_
  rw [map_mul, map_pow, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
    exact Nat.le_of_lt_succ (mem_range.mp hn))

theorem pairCurve_degree (h : K[X]) : (pairCurve h).totalDegree ≤ h.natDegree :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le (coordPoly_degree _ _) (coordPoly_degree _ _))

theorem pairPhase_degree (h : K[X]) (a : K) : (pairPhase h a).totalDegree ≤ h.natDegree := by
  unfold pairPhase
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact coordPoly_degree _ _

private theorem coordPoly_other_degree {i j : Fin 2} (hij : i ≠ j) (h : K[X]) :
    (coordPoly j h).degreeOf i = 0 := by
  unfold coordPoly
  rw [h.as_sum_range_C_mul_X_pow, map_sum]
  refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ _ _).trans ?_)
  refine Finset.sup_le fun n _ => ?_
  rw [map_mul, map_pow, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
  exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
    (MvPolynomial.degreeOf_X_pow_of_ne _ hij).le

private theorem constant_of_degree_zero {f : PlanePoly K}
    (h0 : f.degreeOf 0 = 0) (h1 : f.degreeOf 1 = 0) :
    f = MvPolynomial.C (f.coeff 0) := by
  have hz : f.degrees = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun i => Multiset.count_eq_zero.mp ?_
    rw [← MvPolynomial.degreeOf_def]
    fin_cases i
    · exact h0
    · exact h1
  apply MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
  exact Nat.eq_zero_of_le_zero ((MvPolynomial.totalDegree_le_degrees_card f).trans
    (by rw [hz, Multiset.card_zero]))

theorem pairCurve_ne_zero (hd : h.derivative ≠ 0) : pairCurve h ≠ 0 := by
  intro hzero
  let g := coordPoly 0 h
  have hg : g = -coordPoly 1 h := eq_neg_of_add_eq_zero_left hzero
  have h0 : g.degreeOf 0 = 0 := by
    rw [hg, MvPolynomial.degreeOf_neg]
    exact coordPoly_other_degree (by decide) _
  have he := constant_of_degree_zero h0 (coordPoly_other_degree (by decide) h)
  have he' := congrArg (MvPolynomial.aeval (fun _ : Fin 2 => (X : K[X]))) he
  rw [show g = coordPoly 0 h from rfl, lift_coord, aeval_X_left_apply,
    MvPolynomial.aeval_C, Polynomial.algebraMap_eq] at he'
  exact hd (by conv_lhs => rw [he', derivative_C])

private theorem divisor_other_degree {f g : PlanePoly K} (i : Fin 2)
    (hd : f ∣ g) (hg : g ≠ 0) (hi : g.degreeOf i = 0) : f.degreeOf i = 0 := by
  obtain ⟨u, rfl⟩ := hd
  rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)] at hi
  exact (Nat.add_eq_zero_iff.mp hi).1

private theorem shifted_coord_ne_zero (hd : h.derivative ≠ 0) {a : K} (ha : a ≠ 0)
    (b : K) (i : Fin 2) : MvPolynomial.C a * coordPoly i h - MvPolynomial.C b ≠ 0 := by
  intro he
  have h' := congrArg (MvPolynomial.aeval (fun _ : Fin 2 => (X : K[X]))) he
  rw [map_sub, map_mul, lift_coord, aeval_X_left_apply, MvPolynomial.aeval_C,
    MvPolynomial.aeval_C, map_zero, Polynomial.algebraMap_eq] at h'
  have h'' := congrArg Polynomial.derivative h'
  rw [map_sub, derivative_C_mul, derivative_C, sub_zero, map_zero] at h''
  exact mul_ne_zero (C_ne_zero.mpr ha) hd h''

private theorem shifted_coord_other (h : K[X]) (a b : K) {i j : Fin 2} (hij : i ≠ j) :
    (MvPolynomial.C a * coordPoly j h - MvPolynomial.C b).degreeOf i = 0 := by
  rw [sub_eq_add_neg, ← map_neg]
  refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
  · exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (coordPoly_other_degree hij h).le
  · exact (MvPolynomial.degreeOf_C _ _).le

/-- Condition (C) holds on every absolutely irreducible component. -/
theorem pairPhase_nonconstant (hd : h.derivative ≠ 0) {a : K} (ha : a ≠ 0)
    (b : K) (G : PlanePoly K) (hi : absolutelyIrreducible G) (hg : G ∣ pairCurve h) :
    ¬ G ∣ pairPhase h a - MvPolynomial.C b := by
  intro hf
  have hf' : G ∣ MvPolynomial.C a * coordPoly 1 h - MvPolynomial.C (-b) := by
    convert dvd_sub (dvd_mul_of_dvd_right hg (MvPolynomial.C a)) hf using 1
    rw [pairCurve, pairPhase, map_neg]
    ring
  have h1 := divisor_other_degree 1 hf (shifted_coord_ne_zero hd ha b 0)
    (shifted_coord_other h a b (by decide : (1 : Fin 2) ≠ 0))
  have h0 := divisor_other_degree 0 hf' (shifted_coord_ne_zero hd ha (-b) 1)
    (shifted_coord_other h a (-b) (by decide : (0 : Fin 2) ≠ 1))
  have he := constant_of_degree_zero h0 h1
  have hn : G.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact (ne_zero_of_dvd_ne_zero (pairCurve_ne_zero hd) hg) he
  have hu : IsUnit G := he.symm ▸ (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C
  exact hi.not_isUnit (hu.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K))))

end

theorem onCurve_pairCurve {p : ℕ} [Fact p.Prime] (h : (ZMod p)[X]) :
    onCurve (pairCurve h) = allPairs h := by
  simp only [onCurve, planeEval_pairCurve, allPairs]

end Intersective
