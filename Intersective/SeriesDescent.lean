import Mathlib.RingTheory.PowerSeries.Order
import Intersective.PairDescent
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Appendix E. Descending the unique component through a pair of paths

Evaluation at the two power series takes values in a domain. If the first
partial derivative does not vanish there, precisely one irreducible factor
vanishes, with multiplicity one. Its normalization is fixed by Frobenius.
-/

noncomputable section
open MvPolynomial
namespace Intersective.SeriesDescent
open PairDescent

variable {p : ℕ} [Fact p.Prime]

/-- Make the chosen coefficient of the vanishing factor equal to one. -/
private lemma factor {K R : Type} [Field K] [CommRing R] [IsDomain R]
    (χ : PlanePoly K →+* R) {H : PlanePoly K} (hn : H ≠ 0) (hz : χ H = 0) :
    ∃ g u, Irreducible g ∧ H = g * u ∧ χ g = 0 ∧ ∃ m, g.coeff m = 1 := by
  classical
  let η : PlanePoly K →*₀ K := {
    toFun := fun f => if χ f = 0 then 0 else 1
    map_zero' := by simp
    map_one' := by simp
    map_mul' := by
      intro f g
      simp only [map_mul, mul_eq_zero]
      split_ifs <;> simp_all }
  obtain ⟨g, hg, ⟨u, he⟩, hη⟩ := marked_factor η H hn (by simp [η,hz])
  have hg0 : χ g = 0 := by simpa [η] using hη
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hg.ne_zero
  have hu : IsUnit (C (g.coeff m)⁻¹ : PlanePoly K) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hm)).map C
  refine ⟨g * C (g.coeff m)⁻¹, C (g.coeff m) * u, (irreducible_mul_isUnit hu).mpr hg,
    ?_, by rw [map_mul,hg0,zero_mul], m, ?_⟩
  · rw [he, mul_assoc, ← mul_assoc (C _), ← map_mul, inv_mul_cancel₀ hm, map_one, one_mul]
  · rw [mul_comm, coeff_C_mul, inv_mul_cancel₀ hm]

/-- Frobenius cannot change a normalized factor into a different multiple of it. -/
private lemma fixed_factor {g : PlanePoly (E p)}
    (hn : g ≠ 0) (hd : g ∣ MvPolynomial.map (F p) g) {m} (hm : g.coeff m = 1) :
    MvPolynomial.map (F p) g = g := by
  have hdeg := totalDegree_le_of_support_subset (support_map_subset (F p) g)
  have hne : MvPolynomial.map (F p) g ≠ 0 :=
    (map_ne_zero_iff _ (map_injective (F p) (F p).injective)).mpr hn
  obtain ⟨u, hu⟩ := hd
  rw [hu] at hne hdeg
  rw [totalDegree_mul_of_isDomain hn (right_ne_zero_of_mul hne)] at hdeg
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show u.totalDegree = 0 by omega)
  rw [hc, mul_comm] at hu
  have ha := congrArg (fun z : PlanePoly (E p) => z.coeff m) hu
  rw [coeff_map, coeff_C_mul, hm, map_one, mul_one] at ha
  rw [hu, ← ha, map_one, one_mul]

/-- The product rule distinguishes a single vanishing factor. Frobenius
preserves the original curve and the vanishing locus of the evaluation. -/
lemma component {R : Type} [CommRing R] [IsDomain R] (H : PlanePoly (ZMod p))
    (χ : PlanePoly (E p) →+* R)
    (hF : ∀ g, χ g ≠ 0 → χ (MvPolynomial.map (F p) g) ≠ 0)
    (hz : χ (MvPolynomial.map (inc p) H) = 0)
    (hd : χ (pderiv 0 (MvPolynomial.map (inc p) H)) ≠ 0) :
    HasAbsoluteComponent H := by
  have hn : MvPolynomial.map (inc p) H ≠ 0 := by
    intro he
    simp [he] at hd
  obtain ⟨g,u,hi,he,hg,m,hm⟩ := factor χ hn hz
  have hu : χ u ≠ 0 := by
    rw [he, pderiv_mul, map_add, map_mul, map_mul, hg, zero_mul, add_zero] at hd
    exact right_ne_zero_of_mul hd
  have he' := congrArg (MvPolynomial.map (F p)) he
  rw [MvPolynomial.map_map, show (F p).comp (inc p) = inc p from Subsingleton.elim _ _,
    map_mul, he] at he'
  have hdvd : g ∣ MvPolynomial.map (F p) g := by
    rcases hi.prime.dvd_or_dvd (he' ▸ dvd_mul_right g u :
        g ∣ MvPolynomial.map (F p) g * MvPolynomial.map (F p) u) with h|h
    · exact h
    · obtain ⟨v,hv⟩ := h
      exact (hF u hu (by rw [hv,map_mul,hg,zero_mul])).elim
  have hfix := fixed_factor hi.ne_zero hdvd hm
  rw [hfix] at he'
  have hfix' := (mul_left_cancel₀ hi.ne_zero he').symm
  obtain ⟨G,hG⟩ := descend hfix
  obtain ⟨U,hU⟩ := descend hfix'
  refine ⟨G, by unfold absolutelyIrreducible; rwa [hG], U, ?_⟩
  apply map_injective (inc p) (inc p).injective
  rw [he, map_mul, hG, hU]

/-- The paths are defined over the prime field, so mapping coefficients by
Frobenius commutes with their substitution. -/
lemma frobenius_eval (z : Fin 2 → PowerSeries (ZMod p)) :
    let χ := MvPolynomial.aeval (R := E p) (fun i => PowerSeries.map (inc p) (z i))
    ∀ G : PlanePoly (E p), χ G ≠ 0 → χ (MvPolynomial.map (F p) G) ≠ 0 := by
  intro χ G hG
  have hcomp : χ.toRingHom.comp (MvPolynomial.map (F p)) =
      (PowerSeries.map (F p)).comp χ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [χ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_C, aeval_C]
      exact (PowerSeries.map_C (F p) a).symm
    · intro i
      simp only [χ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_X, aeval_X]
      rw [← RingHom.comp_apply, ← PowerSeries.map_comp,
        show (F p).comp (inc p) = inc p from Subsingleton.elim _ _]
  have h := DFunLike.congr_fun hcomp G
  change χ (MvPolynomial.map (F p) G) = PowerSeries.map (F p) (χ G) at h
  rw [h]
  exact (map_ne_zero_iff _ (PowerSeries.map_injective _ (F p).injective)).mpr hG

end Intersective.SeriesDescent
