import Intersective.GaloisPermutation
import PaperLib.NumberTheory.Chebotarev.Polynomial.FrobeniusDensity
import TauCeti.NumberTheory.NumberField.Frobenius.CycleType

/-! # Appendix F. Positive density of the bad primes

Lean proves Lemma 10.3 by encoding the triples of Appendix F in a single
polynomial. Dedekind's theorem supplies one permutation without a fixed point.
The polynomial Chebotarev density theorem then counts such permutations.
The finitely many exceptions in `detection` do not affect the density. -/
noncomputable section
open Filter Finset Polynomial NumberField Asymptotics
open IsDedekindDomain (HeightOneSpectrum)
open scoped Classical symmDiff
namespace Intersective.Galois

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

private theorem root_iff (f : ℤ[X]) (v : HeightOneSpectrum (𝓞 ℚ)) :
    HasRootMod f (Ideal.absNorm v.asIdeal) ↔ v ∈ f.modRootPrimeSet := by
  rw [mem_modRootPrimeSet_iff_eval₂_eq_zero]
  rfl

private theorem one_iff_root {f : ℤ[X]} (hf : f.Monic) {p : ℕ} [hp : Fact p.Prime] :
    1 ∈ f.factorDegrees p ↔ HasRootMod f p := by
  obtain ⟨v,hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.out
  subst p
  exact (mem_modRootPrimeSet_iff_one_mem_factorDegrees hf).symm.trans (root_iff f v).symm

/-- The factorization at a single bad prime gives a permutation with
no cycle of length one, hence no fixed root. -/
theorem exists_derangement {h f : ℤ[X]} (hs : ¬Symmetry h) (hf : f.Monic)
    (hd : f.discr ≠ 0)
    (he : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], SymmetricAt h p ↔ HasRootMod f p) :
    ∃ σ : (f.map (Int.castRingHom ℚ)).Gal,
      ¬ ∃ α : (f.map (Int.castRingHom ℚ)).rootSet ℂ,
        Polynomial.Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ α = α := by
  obtain ⟨p,hp,hnd,hno⟩ := exists_prime_no_root hs he hd
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ,hσ⟩ :=
    TauCeti.NumberField.exists_gal_fullCycleType_eq_factorizationType f hf p hnd
  refine ⟨σ,?_⟩
  rw [fixed_point_iff_one,hσ,one_iff_root hf]
  exact hno

/-- Prime ideals above the bad primes differ only finitely from the
complement of the set of primes where f has a root. -/
private theorem exceptional {h f : ℤ[X]}
    (he : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], SymmetricAt h p ↔ HasRootMod f p) :
    (symmDiff (rationalSet (IsBad h)) f.modRootPrimeSetᶜ).Finite := by
  apply finite_difference
  filter_upwards [he] with p hp
  rintro v rfl
  rw [Set.mem_compl_iff,← root_iff]
  exact ⟨fun ⟨_,hb⟩ hr => hb (hp.mpr hr),fun hn => ⟨inferInstance,fun hs => hn (hp.mp hs)⟩⟩

theorem prime_density_rat {B : ℕ → Prop} {d : ℝ}
    (hd : NumberField.Set.HasNaturalDensity (rationalSet B) d) : PrimeDensity B d := by
  rw [NumberField.Set.hasNaturalDensity_def] at hd
  simpa only [PrimeDensity,primeCount_rat,TauCeti.primeCount_rat_univ] using hd

/-- The positive density used in the proof of Lemma 10.3. -/
theorem bad_density {h : ℤ[X]} (hn : h ≠ 0) (hs : ¬Symmetry h) :
    ∃ d : ℝ, 0 < d ∧ PrimeDensity (IsBad h) d := by
  obtain ⟨f,hf,hsep,he⟩ := detection hn
  have hd : f.discr ≠ 0 := (hf.discr_ne_zero_iff_separable_map ℚ).mpr hsep
  obtain ⟨σ,hσ⟩ := exists_derangement hs hf hd he
  have hcount := (Polynomial.hasNaturalDensity_modRootPrimeSet hf hd).compl
  have hr := prime_density_rat (hcount.of_finite_symmDiff (exceptional he))
  let P (τ : (f.map (Int.castRingHom ℚ)).Gal) := ∃ α : (f.map (Int.castRingHom ℚ)).rootSet ℂ,
    Polynomial.Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ τ α = α
  obtain ⟨heq,hpos,hl⟩ := complement_proportion (P := P) (σ := σ) hσ
  refine ⟨_,hpos.trans_le hl,?_⟩
  rw [heq]
  exact hr

/-- An asymptotic formula for the count in (y/2,y] in Lemma 10.3. -/
theorem bad_band {h : ℤ[X]} (hn : h ≠ 0) (hs : ¬Symmetry h) :
    ∃ d : ℝ, 0 < d ∧ (fun y : ℝ => ((band (IsBad h) y).card : ℝ)) ~[atTop]
      (fun y => d * y / (2 * Real.log y)) := by
  obtain ⟨d,hd,hcount⟩ := bad_density hn hs
  exact ⟨d,hd,hcount.band_asymptotic hd⟩

/-- The local digit properties and the prime counting input together. -/
theorem bad_prime_input {h : ℤ[X]} (hn : h ≠ 0) : BadPrimeInput h where
  digits := by
    filter_upwards [lifting hn] with p hp
    rintro ⟨hp',hbad⟩
    exact ⟨fun x hx hneg => hbad (hp.2.mpr ⟨x,hx,hneg⟩),coset_stable hp.1⟩
  density := by
    intro hs
    obtain ⟨d,hd,hcount⟩ := bad_density hn hs
    exact density_band ⟨d,hd,hcount.count_asymptotic hd⟩

theorem lower {h : ℤ[X]} (hn : h ≠ 0) (hs : ¬Symmetry h) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      Real.exp (-B * lowerScale N) ≤ delta (values h) N :=
  general_lower hs (bad_prime_input hn)

end Intersective.Galois
