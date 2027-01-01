import Intersective.SeriesLift

/-!
# Section 7. A pair whose composite remains nonzero modulo p

At a prime of good reduction greater than the degree, normalize the two
leading coefficients to units. Solve separately for U₁(t), U₂(t), and then
replace t by t^k₂ and t^k₁. The residue of the resulting common coefficient
is nonzero, exactly as needed for Appendix E.
-/

noncomputable section
open Polynomial
namespace Intersective
namespace SeriesExpansion

variable {R S : Type*} [CommRing R] [CommRing S] {h : ℤ[X]}

lemma constant_map (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.map φ f) = φ (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff]

/-- Match all coefficients after the first term. Modulo t the equation is
a(U^k − u^k) = 0 with derivative ak u^(k−1) at u. -/
lemma unitLift {z a u : R} {k : ℕ} {P : R[X]} (ha : IsUnit a) (hu : IsUnit u)
    (hk : IsUnit (k : R)) (hP : aeval (C z + X) h = X^k * (C a + X * P)) :
    ∃ U : PowerSeries R, PowerSeries.constantCoeff U = u ∧
      aeval (PowerSeries.C z + PowerSeries.X * U) h =
        PowerSeries.C (a * u^k) * PowerSeries.X^k := by
  let F := C a * X^k - C (a*u^k)
  let Q := X^(k+1) * (P.map PowerSeries.C).comp (C PowerSeries.X * X)
  have hz : F.eval u = 0 := by simp [F]
  have hd : IsUnit (F.derivative.eval u) := by
    simpa only [F, map_sub, derivative_C_mul, derivative_C, derivative_X_pow, sub_zero,
      eval_mul, eval_C, eval_pow, eval_X] using ha.mul (hk.mul (hu.pow (k-1)))
  obtain ⟨U,hU,he⟩ := implicitSeries hz hd Q
  have hQ : Q.eval U = U^(k+1) * aeval (PowerSeries.X * U) P := by
    rw [← eval_map_algebraMap]
    simp only [Q, eval_mul, eval_comp, eval_pow, eval_X, eval_C]
    rfl
  dsimp only [F] at he
  rw [map_sub, map_mul, map_pow, aeval_X, aeval_C, aeval_C, hQ] at he
  change PowerSeries.C a * U^k - PowerSeries.C (a*u^k) +
    PowerSeries.X * (U^(k+1) * aeval (PowerSeries.X * U) P) = 0 at he
  have hc := sub_eq_zero.mp (show PowerSeries.C a * U^k +
      PowerSeries.X * (U^(k+1) * aeval (PowerSeries.X * U) P) - PowerSeries.C (a*u^k) = 0 by
    rw [add_sub_right_comm, he])
  refine ⟨U,hU,?_⟩
  rw [translate, hP, map_mul, map_pow, aeval_X, map_add, aeval_C, map_mul, aeval_X,
    ← hc, pow_succ, mul_pow]
  change _ * (PowerSeries.C a + _) = _
  ring

/-- Replacing t by t^j converts the degree k into jk. -/
lemma commonPower {z c : R} {k j : ℕ} (hj : 0 < j) {U : PowerSeries R}
    (he : aeval (PowerSeries.C z + PowerSeries.X * U) h =
      PowerSeries.C c * PowerSeries.X^k) :
    ∃ f : PowerSeries R, PowerSeries.constantCoeff f = z ∧
      aeval f h = PowerSeries.C c * PowerSeries.X^(j*k) := by
  let φ := PowerSeries.expand (R := R) j hj.ne'
  refine ⟨φ (PowerSeries.C z + PowerSeries.X * U),?_,?_⟩
  · simp [φ, zero_pow hj.ne']
  · have ha := aeval_hom φ.toRingHom (PowerSeries.C z + PowerSeries.X * U) h
    rw [he, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, map_pow,
      PowerSeries.expand_C, PowerSeries.expand_X, ← pow_mul] at ha
    exact ha

end SeriesExpansion

open SeriesExpansion
variable {h : ℤ[X]} {p : ℕ} [Fact p.Prime]

/-- The coefficient c is a p-adic unit and both composites are exact monomials. -/
theorem SymmetricAt.unit_series (hs : SymmetricAt h p) (hg : GoodReduction h p)
    (hlt : h.natDegree < p) :
    ∃ (f g : PowerSeries ℤ_[p]) (c : ℤ_[p]) (D : ℕ), IsUnit c ∧ 0 < D ∧
      aeval (PowerSeries.constantCoeff f) h = 0 ∧
      aeval (PowerSeries.constantCoeff g) h = 0 ∧
      aeval f h = PowerSeries.C c * PowerSeries.X^D ∧
      aeval g h = -(PowerSeries.C c * PowerSeries.X^D) := by
  obtain ⟨z,w,a,b,u,v,k,j,hk,hj,P,Q,ha,hb,hu,hv,hP,hQ,ho⟩ := hs.unit_pair hg
  have small {r : ℕ} (hr : r ∈ Finset.Icc 1 h.natDegree) : IsUnit (r : ℤ_[p]) := by
    obtain ⟨hr1,hr2⟩ := Finset.mem_Icc.mp hr
    rw [← residue_ne_zero_iff_unit, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hr1 (hr2.trans_lt hlt)
  obtain ⟨U,_,hU⟩ := unitLift ha hu (small hk) hP
  obtain ⟨V,_,hV⟩ := unitLift hb hv (small hj) hQ
  have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
  have hj0 : 0 < j := (Finset.mem_Icc.mp hj).1
  obtain ⟨f,hf,hef⟩ := commonPower hj0 hU
  obtain ⟨g,hg,heg⟩ := commonPower hk0 hV
  obtain ⟨L,hL⟩ := scale_expansion hP u
  obtain ⟨M,hM⟩ := scale_expansion hQ v
  refine ⟨f,g,a*u^k,j*k,ha.mul (hu.pow _),Nat.mul_pos hj0 hk0,?_,?_,hef,?_⟩
  · rw [hf, expansion_root hk0 hL]
  · rw [hg, expansion_root hj0 hM]
  · rw [heg,ho,map_neg,neg_mul,neg_neg,mul_comm j]

/-- Reduction modulo p of the normalized paths for Appendix E. -/
theorem SymmetricAt.residue_series (hs : SymmetricAt h p) (hg : GoodReduction h p)
    (hlt : h.natDegree < p) :
    ∃ f g : PowerSeries (ZMod p), OppositeSeries h f g := by
  obtain ⟨f,g,c,D,hc,_,hf,hg,hF,hG⟩ := hs.unit_series hg hlt
  let φ : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  refine ⟨PowerSeries.map φ f,PowerSeries.map φ g,?_,?_,?_,?_⟩
  · rw [constant_map, aeval_hom, hf, map_zero]
  · rw [constant_map, aeval_hom, hg, map_zero]
  · rw [aeval_hom, aeval_hom, hF, hG, map_neg, neg_neg]
  · rw [aeval_hom,hF,map_mul,map_pow,PowerSeries.map_C,PowerSeries.map_X]
    have hu : φ c ≠ 0 := residue_ne_zero_iff_unit.mpr hc
    exact mul_ne_zero ((map_ne_zero_iff _ PowerSeries.C_injective).mpr hu)
      (pow_ne_zero _ PowerSeries.X_ne_zero)

end Intersective
