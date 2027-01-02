import Intersective.SeriesFixed
import Intersective.SeriesValues
import Intersective.GaloisDensity

/-!
# Symmetry and the fixed-triple criterion

Apply the auxiliary polynomial over the fixed field of each
automorphism of the algebraic closure. Surjectivity of restriction
then reduces the fixed-triple criterion to a statement about permutations
of the roots of a single polynomial. Dedekind and Chebotarev give the
two implications between this and the local condition.
-/
noncomputable section
open Filter Polynomial NumberField
open scoped Classical symmDiff
namespace Intersective
namespace Galois

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Every permutation in the Galois group fixes at least one complex root. -/
def EveryPermutationFixes (f : ℤ[X]) : Prop :=
  let F := f.map (Int.castRingHom ℚ)
  ∀ σ : F.Gal, ∃ x : F.rootSet ℂ, Polynomial.Gal.galActionHom F ℂ σ x = x

/-- Passing from the algebraic closure to the splitting field does not
change the fixed-root condition. -/
theorem every_permutation_iff {f : ℤ[X]} (hf : f.Monic) :
    EveryPermutationFixes f ↔
      ∀ σ : Closure ≃ₐ[ℚ] Closure, ∃ x : Closure, σ x = x ∧ aeval x f = 0 := by
  let F := f.map (Int.castRingHom ℚ)
  have hF : F ≠ 0 := (hf.map _).ne_zero
  let : Fact (F.map (algebraMap ℚ Closure)).Splits := ⟨IsAlgClosed.splits _⟩
  have he (x : Closure) : aeval x F = aeval x f := aeval_map_algebraMap ℚ x f
  constructor
  · intro H σ
    obtain ⟨x,hx⟩ := H (Polynomial.Gal.restrict F Closure σ)
    let y := Polynomial.Gal.rootsEquivRoots F ℂ Closure x
    have hy : Polynomial.Gal.restrict F Closure σ • y = y := by
      unfold y
      rw [Polynomial.Gal.smul_rootsEquivRoots]
      exact congrArg (Polynomial.Gal.rootsEquivRoots F ℂ Closure) hx
    refine ⟨y,?_,(he y).symm.trans (mem_rootSet.mp y.property).2⟩
    rw [← Polynomial.Gal.restrict_smul,hy]
  · intro H τ
    obtain ⟨σ,rfl⟩ := Polynomial.Gal.restrict_surjective F Closure τ
    obtain ⟨x,hx,hf'⟩ := H σ
    let y : F.rootSet Closure := ⟨x,mem_rootSet.mpr ⟨hF,(he x).trans hf'⟩⟩
    have hy : Polynomial.Gal.restrict F Closure σ • y = y := by
      apply Subtype.ext
      rw [Polynomial.Gal.restrict_smul]
      exact hx
    refine ⟨Polynomial.Gal.rootsEquivRoots F Closure ℂ y,?_⟩
    exact (Polynomial.Gal.smul_rootsEquivRoots F Closure ℂ _ y).trans
      (congrArg (Polynomial.Gal.rootsEquivRoots F Closure ℂ) hy)

/-- If almost every prime admits a root of the detector then Chebotarev
rules out any permutation without a fixed root. -/
theorem every_permutation_of_eventually {f : ℤ[X]} (hf : f.Monic) (hd : f.discr ≠ 0)
    (he : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], HasRootMod f p) :
    EveryPermutationFixes f := by
  have hfin : (f.modRootPrimeSetᶜ).Finite := by
    have hdiff : (symmDiff (rationalSet (fun _ => False)) f.modRootPrimeSetᶜ).Finite := by
      apply finite_difference
      filter_upwards [he] with p hp
      rintro v rfl
      rw [Set.mem_compl_iff,mem_modRootPrimeSet_iff_eval₂_eq_zero]
      exact ⟨False.elim,fun h => h hp⟩
    exact hdiff.subset fun _ hv => Or.inr ⟨hv,fun h => h⟩
  intro σ
  by_contra hσ
  let P (τ : (f.map (Int.castRingHom ℚ)).Gal) := ∃ α : (f.map (Int.castRingHom ℚ)).rootSet ℂ,
    Polynomial.Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ τ α = α
  obtain ⟨heq,hpos,hl⟩ := complement_proportion (P:=P) (σ:=σ) hσ
  have hdens := (Polynomial.hasNaturalDensity_modRootPrimeSet hf hd).compl
  exact (hdens.infinite ((hpos.trans_le hl).trans_eq heq).ne') hfin

/-- Combine the polynomial criterion with Dedekind and Chebotarev. -/
theorem symmetry_iff_permutations {h f : ℤ[X]} (hf : f.Monic) (hd : f.discr ≠ 0)
    (he : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], SymmetricAt h p ↔ HasRootMod f p) :
    Symmetry h ↔ EveryPermutationFixes f := by
  constructor
  · rintro ⟨N,hN⟩
    apply every_permutation_of_eventually hf hd
    filter_upwards [he,eventually_gt_atTop N] with p hP hp
    intro hpr
    exact hP.mp (hN p hp)
  · intro hfix
    by_contra hs
    obtain ⟨σ,hσ⟩ := exists_derangement hs hf hd he
    exact hσ (hfix σ)

/-- The fixed-triple criterion is equivalent to matching the leading terms. -/
theorem fixed_triples_iff_symmetry {h : ℤ[X]} (hn : h ≠ 0) :
    FixedTriples h ↔ Symmetry h := by
  obtain ⟨f,hf,hsep,he⟩ := polynomial_exists h
  have hd : f.discr ≠ 0 := (hf.discr_ne_zero_iff_separable_map ℚ).mpr hsep
  rw [fixed_triples_detector hn he,← every_permutation_iff hf]
  symm
  apply symmetry_iff_permutations hf hd
  filter_upwards [solvable_iff hn,good_reduction hf.ne_zero] with p hs hg
  intro hp
  exact hs.symm.trans ((he ℚ_[p]).trans (padic_iff_mod hf hg))

end Galois

/-- Global equivalences including the fixed-triple criterion of the October 14 draft.
For the local equivalences in Lemma 6.1, see GoodPrime.lean. -/
theorem four_formulations {h : ℤ[X]} (hn : h ≠ 0) :
    List.TFAE [Galois.FixedTriples h, OppositeValues h, Symmetry h, SeriesSymmetry h] := by
  tfae_have 1 ↔ 3 := Galois.fixed_triples_iff_symmetry hn
  tfae_have 2 ↔ 4 := opposite_values_iff hn
  tfae_have 4 ↔ 3 := seriesSymmetry_iff
  tfae_finish

end Intersective
