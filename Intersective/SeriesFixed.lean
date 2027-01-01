import Intersective.GaloisSeries

/-!
# Section 2. The Galois formulation of symmetry

The multiplicity at a root is the order of the first nonzero Taylor
coefficient, whose value in characteristic zero is the corresponding
derivative divided by the factorial. For each individual automorphism
the first formulation asks for a triple over its fixed field.
-/
open Polynomial Finset
noncomputable section
namespace Intersective.Galois

variable {h : ℤ[X]} {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
/-- The Taylor order used in Appendix G agrees with root multiplicity. -/
theorem Root.multiplicity {z : K} {r : ℕ} (hz : Root h r z) :
    (h.map (algebraMap ℤ K)).rootMultiplicity z = r := by
  let H := h.map (algebraMap ℤ K)
  have he (j : ℕ) : (taylor z H).coeff j = aeval z (hasseDeriv j h) := by
    rw [taylor_coeff,show H = _ from rfl,hasseDeriv_map,aeval_def,eval₂_eq_eval_map]
  have hn : H ≠ 0 := by
    intro hn
    exact hz.2 (by rw [← he,hn,map_zero,coeff_zero])
  obtain ⟨q,hq,hnd⟩ := H.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn z
  let m := H.rootMultiplicity z
  have ht : taylor z H = X^m * taylor z q := by
    calc
      _ = taylor z ((X-C z)^m*q) := congrArg (taylor z) hq
      _ = _ := by rw [taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
  have hu := hz.2
  rw [← he,ht,coeff_X_pow_mul'] at hu
  change m = r
  apply le_antisymm
  · exact le_of_not_gt fun hr => hu (ite_eq_right hr.not_ge)
  · by_contra! hl
    have h0 := hz.1 m hl
    rw [← he,ht,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,taylor_coeff_zero] at h0
    exact hnd (dvd_iff_isRoot.mpr h0)

/-- The quotient h⁽ʳ⁾(z) / r! in the first formulation. -/
def derivativeQuotient (h : ℤ[X]) (z : K) (r : ℕ) : K :=
  aeval z ((derivative^[r]) h) / r.factorial

theorem derivativeQuotient_eq (h : ℤ[X]) (z : K) (r : ℕ) :
    derivativeQuotient h z r = aeval z (hasseDeriv r h) := by
  have hn : (r.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [derivativeQuotient,← factorial_smul_hasseDeriv,LinearMap.smul_apply,
    map_nsmul,nsmul_eq_mul,mul_div_cancel_left₀ _ hn]

/-- The equation with the two actual multiplicities of the specified roots. -/
def RootPair (h : ℤ[X]) (z w t : K) : Prop :=
  let H := h.map (algebraMap ℤ K)
  let r := H.rootMultiplicity z
  let s := H.rootMultiplicity w
  aeval z h = 0 ∧ aeval w h = 0 ∧ t ≠ 0 ∧
    t ^ Nat.gcd r s = -derivativeQuotient h z r / derivativeQuotient h w s

theorem rootPair_iff (hn : h ≠ 0) {z w t : K} : RootPair h z w t ↔ Valid h z w t := by
  simp only [RootPair,derivativeQuotient_eq]
  constructor
  · rintro ⟨hz,hw,_,he⟩
    obtain ⟨r,hr,hrz⟩ := exists_order hn hz
    obtain ⟨s,hs,hsw⟩ := exists_order hn hw
    rw [hrz.multiplicity,hsw.multiplicity] at he
    exact ⟨r,hr,s,hs,hrz,hsw,he⟩
  · rintro ⟨r,hr,s,hs,hrz,hsw,he⟩
    have hr0 : 0 < r := (mem_Icc.mp hr).1
    have hs0 : 0 < s := (mem_Icc.mp hs).1
    rw [hrz.multiplicity,hsw.multiplicity]
    refine ⟨hrz.eval_zero hr0,hsw.eval_zero hs0,?_,he⟩
    rintro rfl
    rw [zero_pow (Nat.gcd_pos_of_pos_left s hr0).ne'] at he
    exact div_ne_zero (neg_ne_zero.mpr hrz.2) hsw.2 he.symm

/-- Formulation 1. The triple may depend on σ. -/
def FixedTriples (h : ℤ[X]) : Prop :=
  ∀ σ : Closure ≃ₐ[ℚ] Closure, ∃ z w t : Closure,
    σ z = z ∧ σ w = w ∧ σ t = t ∧ RootPair h z w t

def fixed (σ : Closure ≃ₐ[ℚ] Closure) : IntermediateField ℚ Closure :=
  σ.toAlgHom.fieldEqualizer (AlgHom.id ℚ Closure)

theorem fixed_triples_iff (hn : h ≠ 0) :
    FixedTriples h ↔ ∀ σ : Closure ≃ₐ[ℚ] Closure, Solvable h (fixed σ) := by
  apply forall_congr'
  intro σ
  rw [solvable_iff_valid]
  let φ := (fixed σ).val.toRingHom
  constructor
  · rintro ⟨z,w,t,hz,hw,ht,hr⟩
    refine ⟨⟨z,hz⟩,⟨w,hw⟩,⟨t,ht⟩,?_⟩
    exact (valid_map φ).mp ((rootPair_iff hn).mp hr)
  · rintro ⟨z,w,t,hr⟩
    exact ⟨z,w,t,z.property,w.property,t.property,(rootPair_iff hn).mpr ((valid_map φ).mpr hr)⟩

/-- Once a single polynomial has been chosen as in Appendix G, the same
polynomial detects the fixed triples for every automorphism. -/
theorem fixed_triples_detector (hn : h ≠ 0) {f : ℤ[X]}
    (he : ∀ (K : Type) [Field K] [CharZero K], Solvable h K ↔ ∃ x : K, aeval x f = 0) :
    FixedTriples h ↔ ∀ σ : Closure ≃ₐ[ℚ] Closure, ∃ x : Closure, σ x = x ∧ aeval x f = 0 := by
  rw [fixed_triples_iff hn]
  apply forall_congr'
  intro σ
  rw [he (fixed σ)]
  let φ := (fixed σ).val.toRingHom
  have hx (x : fixed σ) : aeval (x:Closure) f = 0 ↔ aeval x f = 0 := by
    change aeval (φ x) f = 0 ↔ _
    rw [SeriesExpansion.aeval_hom,map_eq_zero_iff φ φ.injective]
  exact ⟨fun ⟨x,hx'⟩ => ⟨x,x.property,(hx x).mpr hx'⟩,
    fun ⟨x,hx',hf⟩ => ⟨⟨x,hx'⟩,(hx _).mp hf⟩⟩

end Intersective.Galois
