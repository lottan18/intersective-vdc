import Intersective.GaloisTriples
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # A single polynomial detecting embeddings for the triples of Appendix F

Choose an integral primitive element of each field, then multiply its
monic minimal polynomial into the product only once. -/
noncomputable section
open Polynomial Finset IntermediateField
namespace Intersective.Galois

/-- Clearing denominators preserves the generated field. -/
theorem integral_generator (E : Type) [Field E] [CharZero E] [FiniteDimensional ℚ E] :
    ∃ θ : E, IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = ⊤ := by
  obtain ⟨α,hα⟩ := Field.exists_primitive_element ℚ E
  have ha : IsAlgebraic ℤ α := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨n,hn,hi⟩ := ha.exists_integral_multiple
  refine ⟨n • α,hi,top_unique ?_⟩
  rw [← hα,adjoin_simple_le_iff]
  have hne : (n:E) ≠ 0 := by exact_mod_cast hn
  have he : (n • α) / (n:E) = α := by rw [zsmul_eq_mul,mul_div_cancel_left₀ _ hne]
  have hmem := (ℚ⟮n • α⟯).div_mem (mem_adjoin_simple_self ℚ _) ((ℚ⟮n • α⟯).intCast_mem n)
  rwa [he] at hmem

/-- A root in the target gives an embedding by evaluating polynomials
in the primitive element there. -/
theorem embedding_iff_root {E K : Type} [Field E] [CharZero E] [Field K] [CharZero K]
    {θ : E} (hi : IsIntegral ℤ θ) (hθ : ℚ⟮θ⟯ = ⊤) :
    Nonempty (E →ₐ[ℚ] K) ↔ ∃ x : K, aeval x (minpoly ℤ θ) = 0 := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ θ,?_⟩
    have he := aeval_algHom_apply φ.toRingHom.toIntAlgHom θ (minpoly ℤ θ)
    rw [minpoly.aeval,map_zero] at he
    exact he
  · rintro ⟨x,hx⟩
    have hi' : IsIntegral ℚ θ :=
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).mp hi.isAlgebraic).isIntegral
    have he : aeval x (minpoly ℚ θ) = 0 := by
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,aeval_map_algebraMap,hx]
    let ψ := AdjoinRoot.liftAlgHom (minpoly ℚ θ) (Algebra.ofId ℚ K) x he
    have hφ : Nonempty (ℚ⟮θ⟯ →ₐ[ℚ] K) :=
      ⟨ψ.comp (adjoinRootEquivAdjoin ℚ hi').symm.toAlgHom⟩
    rw [hθ] at hφ
    obtain ⟨φ⟩ := hφ
    exact ⟨φ.comp topEquiv.symm.toAlgHom⟩

theorem field_polynomial (E : Type) [Field E] [CharZero E] [FiniteDimensional ℚ E] :
    ∃ f : ℤ[X], f.Monic ∧ Irreducible f ∧
      ∀ (K : Type) [Field K] [CharZero K], Nonempty (E →ₐ[ℚ] K) ↔ ∃ x : K, aeval x f = 0 := by
  obtain ⟨θ,hi,hθ⟩ := integral_generator E
  exact ⟨minpoly ℤ θ,minpoly.monic hi,minpoly.irreducible hi,fun _ _ _ => embedding_iff_root hi hθ⟩

/-- Taking a product over a finset removes repeated irreducible factors.
Monicity ensures two distinct factors cannot even be associates. -/
theorem separable_product {P : Finset ℤ[X]} (hp : ∀ f ∈ P, f.Monic ∧ Irreducible f) :
    ((∏ f ∈ P, f).map (algebraMap ℤ ℚ)).Separable := by
  let φ := algebraMap ℤ ℚ
  have hirr (f : ℤ[X]) (hf : f ∈ P) : Irreducible (f.map φ) :=
    (hp f hf).1.irreducible_iff_irreducible_map_fraction_map.mp (hp f hf).2
  rw [Polynomial.map_prod,PerfectField.separable_iff_squarefree]
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun f hf => (hirr f hf).squarefree
  intro f hf g hg hne
  apply (hirr f hf).isRelPrime_iff_not_dvd.mpr
  intro hd
  have he := eq_of_monic_of_associated ((hp f hf).1.map φ) ((hp g hg).1.map φ)
    ((hirr f hf).associated_of_dvd (hirr g hg) hd)
  exact hne (Polynomial.map_injective φ (by exact Int.cast_injective) he)

/-- The same monic polynomial works for all characteristic zero targets. -/
theorem polynomial_exists (h : ℤ[X]) :
    ∃ f : ℤ[X], f.Monic ∧ (f.map (algebraMap ℤ ℚ)).Separable ∧
      ∀ (K : Type) [Field K] [CharZero K], Solvable h K ↔ ∃ x : K, aeval x f = 0 := by
  classical
  let E (u : triples h) := generated u.val.1 u.val.2.1 u.val.2.2
  have hE (u : triples h) : FiniteDimensional ℚ (E u) := (mem_triples.mp u.property).finite
  have hex (u : triples h) := field_polynomial (E u)
  choose f hf hi he using hex
  let P := univ.image f
  have hp (g : ℤ[X]) (hg : g ∈ P) : g.Monic ∧ Irreducible g := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    exact ⟨hf u,hi u⟩
  refine ⟨∏ g ∈ P, g,monic_prod_of_monic P _ (fun g hg => (hp g hg).1),
    separable_product hp,?_⟩
  intro K _ _
  rw [solvable_iff_embedding]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨x,hx⟩ := (he u K).mp hu
    refine ⟨x,?_⟩
    rw [_root_.map_prod,prod_eq_zero_iff]
    exact ⟨f u,mem_image.mpr ⟨u,mem_univ _,rfl⟩,hx⟩
  · rintro ⟨x,hx⟩
    rw [_root_.map_prod,prod_eq_zero_iff] at hx
    obtain ⟨g,hg,hgx⟩ := hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hg
    exact ⟨u,(he u K).mpr ⟨x,hgx⟩⟩

end Intersective.Galois
