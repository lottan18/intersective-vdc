import Intersective.SeriesDescent
import Intersective.SeriesUnits

/-!
# Appendix E. The component of h(X)+h(Y) selected by the two series

Over the algebraic closure the first partial derivative is h'(f), which
cannot vanish because h' is nonzero and f is nonconstant. Evaluating the
curve and its derivative gives the two inputs to the descent argument.
-/

noncomputable section
open Polynomial
namespace Intersective
namespace SeriesDescent
open PairDescent

variable {K L : Type} [Field K] [Field L] {p : ℕ} [Fact p.Prime] {h : ℤ[X]}

lemma derivative_ne_zero {P : (ZMod p)[X]} (hd : 0 < P.natDegree)
    (hlt : P.natDegree < p) : P.derivative ≠ 0 := by
  have hP : P ≠ 0 := by rintro rfl; simp at hd
  have hn : (P.natDegree : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hd hlt
  intro he
  have hh := congrArg (fun Q : (ZMod p)[X] => Q.coeff (P.natDegree - 1)) he
  rw [coeff_derivative, coeff_zero, ← Nat.cast_add_one, Nat.sub_add_cancel hd] at hh
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hP) hn hh

/-- A nonzero polynomial cannot vanish at a nonconstant series. The factors
over the algebraic closure are the linear factors X − a. -/
lemma eval_nonconstant [IsAlgClosed K] {P : K[X]} (hp : P ≠ 0)
    {f : PowerSeries K} (hf : ∀ a, f ≠ PowerSeries.C a) : aeval f P ≠ 0 := by
  rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul, aeval_C, map_multiset_prod]
  apply mul_ne_zero
  · exact (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr (leadingCoeff_ne_zero.mpr hp)
  · rw [ne_eq, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    rintro ⟨Q,hQ,h0⟩
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hQ
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h0
    exact hf a h0

lemma map_coord (φ : K →+* L) (i : Fin 2) (P : K[X]) :
    MvPolynomial.map φ (coordPoly i P) = coordPoly i (P.map φ) := by
  induction P using Polynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    simp only [coordPoly, map_add, Polynomial.map_add] at *
    rw [h₁,h₂]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [coordPoly, map_mul, map_pow, aeval_C, aeval_X, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, MvPolynomial.map_X,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C]

lemma pderiv_coord (i : Fin 2) (P : K[X]) :
    MvPolynomial.pderiv 0 (coordPoly i P) =
      coordPoly i P.derivative * MvPolynomial.pderiv 0 (MvPolynomial.X i) := by
  induction P using Polynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    simp only [coordPoly, map_add, add_mul] at *
    rw [h₁,h₂]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [coordPoly, map_mul, map_pow, aeval_C, aeval_X, derivative_C_mul,
      derivative_X_pow, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_pow, map_natCast, mul_assoc]

lemma pderiv_curve (P : K[X]) : MvPolynomial.pderiv 0 (pairCurve P) =
    coordPoly 0 P.derivative := by
  rw [pairCurve,map_add,pderiv_coord,pderiv_coord,MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),mul_one,mul_zero,add_zero]

lemma eval_coord (z : Fin 2 → PowerSeries K) (i : Fin 2) (P : K[X]) :
    MvPolynomial.aeval z (coordPoly i P) = aeval (z i) P := by
  rw [coordPoly, ← aeval_algHom_apply, MvPolynomial.aeval_X]

lemma nonconstant {f g : PowerSeries K} (hs : OppositeSeries h f g) :
    ∀ a, f ≠ PowerSeries.C a := by
  intro a hfa
  have hz := hs.1
  rw [hfa,PowerSeries.constantCoeff_C] at hz
  exact hs.2.2.2 (by rw [hfa,SeriesExpansion.aeval_hom,hz,map_zero])

lemma pos_degree {f g : PowerSeries K} (hs : OppositeSeries h f g) :
    0 < (h.map (algebraMap ℤ K)).natDegree := by
  by_contra! hle
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle)
  have hz := hs.1
  have hn := hs.2.2.2
  rw [← aeval_map_algebraMap K,he,aeval_C] at hz
  change (h.map (algebraMap ℤ K)).coeff 0 = 0 at hz
  rw [← aeval_map_algebraMap K,he,hz,map_zero,map_zero] at hn
  exact hn rfl

lemma extend {f g : PowerSeries K} (hs : OppositeSeries h f g) (φ : K →+* L) :
    OppositeSeries h (PowerSeries.map φ f) (PowerSeries.map φ g) := by
  obtain ⟨hf,hg,he,hn⟩ := hs
  unfold OppositeSeries
  rw [SeriesExpansion.constant_map,SeriesExpansion.constant_map,
      SeriesExpansion.aeval_hom φ, SeriesExpansion.aeval_hom φ, hf,hg,map_zero,
      SeriesExpansion.aeval_hom (PowerSeries.map φ), SeriesExpansion.aeval_hom (PowerSeries.map φ)]
  refine ⟨rfl,rfl,by rw [he,map_neg],?_⟩
  exact (map_ne_zero_iff _ (PowerSeries.map_injective _ φ.injective)).mpr hn

/-- The series directly select an absolutely irreducible factor over Fₚ. -/
theorem from_series {f g : PowerSeries (ZMod p)} (hs : OppositeSeries h f g)
    (hlt : h.natDegree < p) :
    let P := h.map (algebraMap ℤ (ZMod p))
    P.derivative ≠ 0 ∧ HasAbsoluteComponent (pairCurve P) := by
  intro P
  have hd := derivative_ne_zero (pos_degree hs) (natDegree_map_le.trans_lt hlt)
  refine ⟨hd,?_⟩
  let z : Fin 2 → PowerSeries (ZMod p) := ![f,g]
  let Z := fun i => PowerSeries.map (inc p) (z i)
  let χ := MvPolynomial.aeval (R := E p) Z
  have hs' := extend hs (inc p)
  have hz : MvPolynomial.map (inc p) (pairCurve P) = pairCurve (P.map (inc p)) := by
    rw [pairCurve,map_add,map_coord,map_coord,pairCurve]
  refine component (pairCurve P) χ.toRingHom (frobenius_eval z) ?_ ?_
  · change MvPolynomial.aeval Z _ = _
    rw [hz,pairCurve,map_add,eval_coord,eval_coord]
    have he : P.map (inc p) = h.map (algebraMap ℤ (E p)) := by
      dsimp only [P]
      rw [Polynomial.map_map, Subsingleton.elim
        ((inc p).comp (algebraMap ℤ (ZMod p))) (algebraMap ℤ (E p))]
    rw [he,aeval_map_algebraMap,aeval_map_algebraMap,← eq_neg_iff_add_eq_zero]
    exact hs'.2.2.1
  · change MvPolynomial.aeval Z _ ≠ _
    rw [hz,pderiv_curve,eval_coord,derivative_map]
    have hd' := (Polynomial.map_ne_zero_iff (inc p).injective).mpr hd
    exact eval_nonconstant hd' (nonconstant hs')

end SeriesDescent

theorem SymmetricAt.component {h : ℤ[X]} {p : ℕ} [Fact p.Prime]
    (hs : SymmetricAt h p) (hg : GoodReduction h p) (hlt : h.natDegree < p) :
    let P := h.map (algebraMap ℤ (ZMod p))
    P.derivative ≠ 0 ∧ HasAbsoluteComponent (pairCurve P) := by
  obtain ⟨f,g,hfg⟩ := hs.residue_series hg hlt
  exact SeriesDescent.from_series hfg hlt

end Intersective
