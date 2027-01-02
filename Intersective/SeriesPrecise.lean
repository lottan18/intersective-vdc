import Intersective.SeriesFormulations

/-!
# Root multiplicities in the Taylor expansions and the common detector

The vanishing of every lower coefficient and nonvanishing of the next
one enforces the actual root multiplicity, even at small primes.
-/
noncomputable section
open Filter Polynomial
namespace Intersective

variable {h : ℤ[X]} {p : ℕ} [Fact p.Prime]

/-- A nonzero scale does not affect the order in the Taylor expansion.
In particular it need not be a unit. -/
theorem scaled_multiplicity {z u c : ℤ_[p]} {r : ℕ} {P : ℤ_[p][X]}
    (hu : u ≠ 0) (hc : c ≠ 0)
    (he : aeval (C z + C u * X) h = C c * X^r + X^(r+1) * P) :
    (h.map (algebraMap ℤ ℤ_[p])).rootMultiplicity z = r := by
  let H := h.map (algebraMap ℤ ℤ_[p])
  let m := H.rootMultiplicity z
  have ht (Y : ℤ_[p][X]) : aeval Y h = H.comp Y := by
    rw [aeval_eq_aeval_map (φ := algebraMap ℤ ℤ_[p]) (Subsingleton.elim ..),← comp_eq_aeval]
  have hn : H ≠ 0 := by
    intro hz
    have hh := congrArg (fun F : ℤ_[p][X] => F.coeff r) he
    rw [ht,hz,zero_comp] at hh
    simp [coeff_X_pow_mul'] at hh
    exact hc hh.symm
  obtain ⟨Q,hQ,hnd⟩ := H.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn z
  have hq : Q.eval z ≠ 0 := fun hz => hnd (dvd_iff_isRoot.mpr hz)
  have hd : X ∣ Q.comp (C z + X) - C (Q.eval z) := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    simp [eval_comp]
  obtain ⟨L,hL⟩ := hd
  have htr : aeval (C z + X) h = X^m * (C (Q.eval z) + X*L) := by
    rw [ht,← hL,add_sub_cancel]
    calc
      _ = ((X-C z)^m * Q).comp (C z + X) := congrArg (fun A => A.comp (C z + X)) hQ
      _ = _ := by rw [mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_left]
  obtain ⟨R,hR⟩ := scale_expansion htr u
  exact (leading_unique (mul_ne_zero hq (pow_ne_zero _ hu)) hc (hR.symm.trans he)).1

/-- The leading-term condition with k₁ and k₂ equal to the root multiplicities. -/
def TaylorAt (h : ℤ[X]) (p : ℕ) [Fact p.Prime] : Prop :=
  let H := h.map (algebraMap ℤ ℤ_[p])
  ∃ z w u v c : ℤ_[p], aeval z h = 0 ∧ aeval w h = 0 ∧
    u ≠ 0 ∧ v ≠ 0 ∧ c ≠ 0 ∧ ∃ P Q : ℤ_[p][X],
      aeval (C z + C u * X) h =
        C c * X^(H.rootMultiplicity z) + X^(H.rootMultiplicity z+1)*P ∧
      aeval (C w + C v * X) h =
        -(C c * X^(H.rootMultiplicity w)) + X^(H.rootMultiplicity w+1)*Q

theorem taylor_at_iff (hn : h ≠ 0) : TaylorAt h p ↔ SymmetricAt h p := by
  constructor
  · rintro ⟨z,w,u,v,c,hz,hw,hu,hv,hc,P,Q,hP,hQ⟩
    have hn' : h.map (algebraMap ℤ ℤ_[p]) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (by exact Int.cast_injective)).mpr hn
    refine ⟨z,w,u,v,c,hu,hv,hc,_,_,?_,?_,P,Q,hP,hQ⟩
    · rw [rootMultiplicity_pos hn', IsRoot, eval_map_algebraMap,hz]
    · rw [rootMultiplicity_pos hn', IsRoot, eval_map_algebraMap,hw]
  · rintro ⟨z,w,u,v,c,hu,hv,hc,r,s,hr,hs,P,Q,hP,hQ⟩
    have hQ' := hQ
    rw [← neg_mul,← map_neg] at hQ'
    refine ⟨z,w,u,v,c,expansion_root hr hP,expansion_root hs hQ',hu,hv,hc,P,Q,?_⟩
    rw [scaled_multiplicity hu hc hP, scaled_multiplicity hv (neg_ne_zero.mpr hc) hQ']
    exact ⟨hP,hQ⟩

def TaylorSymmetry (h : ℤ[X]) : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], N < p → TaylorAt h p

theorem taylor_iff_symmetry (hn : h ≠ 0) : TaylorSymmetry h ↔ Symmetry h := by
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨N,fun p _ hp => (taylor_at_iff hn).mp (hN p hp)⟩
  · rintro ⟨N,hN⟩
    exact ⟨N,fun p _ hp => (taylor_at_iff hn).mpr (hN p hp)⟩

/-- The four formulations using the actual derivative quotients in the
first, and the actual root multiplicities in the third. -/
theorem four_formulations_precise (hn : h ≠ 0) :
    List.TFAE [Galois.FixedTriples h, OppositeValues h, TaylorSymmetry h, SeriesSymmetry h] := by
  tfae_have 1 ↔ 3 := (Galois.fixed_triples_iff_symmetry hn).trans (taylor_iff_symmetry hn).symm
  tfae_have 2 ↔ 4 := opposite_values_iff hn
  tfae_have 4 ↔ 3 := seriesSymmetry_iff.trans (taylor_iff_symmetry hn).symm
  tfae_finish

namespace Galois

/-- The same nonconstant monic polynomial, with each irreducible factor
included once, detects all three conditions. -/
theorem common_detector (hk : 0 < h.natDegree) :
    ∃ f : ℤ[X], 0 < f.natDegree ∧ f.Monic ∧ (f.aroots ℂ).Nodup ∧ f.discr ≠ 0 ∧
      (∀ (K : Type) [Field K] [CharZero K], Solvable h K ↔ ∃ x : K, aeval x f = 0) ∧
      (FixedTriples h ↔ EveryPermutationFixes f) ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], SeriesSymmetricAt h p ↔ HasRootMod f p := by
  have hn : h ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨f,hf,hsep,he⟩ := polynomial_exists h
  have hdeg : 0 < f.natDegree := by
    obtain ⟨x,hx⟩ := (he Closure).mp (solvable_closure hk)
    by_contra! hdeg
    have hlead := hf.leadingCoeff
    rw [leadingCoeff,Nat.eq_zero_of_le_zero hdeg] at hlead
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg),hlead,map_one,map_one] at hx
    exact one_ne_zero hx
  refine ⟨f,hdeg,hf,?_,(hf.discr_ne_zero_iff_separable_map ℚ).mpr hsep,he,
    (fixed_triples_detector hn he).trans (every_permutation_iff hf).symm,?_⟩
  · rw [aroots_def,IsScalarTower.algebraMap_eq ℤ ℚ ℂ,← Polynomial.map_map]
    exact nodup_roots hsep.map
  · filter_upwards [solvable_iff hn,good_reduction hf.ne_zero] with p hp hg
    intro hpr
    exact seriesSymmetricAt_iff.trans (hp.symm.trans ((he ℚ_[p]).trans (padic_iff_mod hf hg)))

end Galois
end Intersective
