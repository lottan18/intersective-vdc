import Intersective.FrobenianDensity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Rat
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-! # Appendix F. Rational prime counts

We use inclusive cutoffs throughout. The norm identifies the prime ideals
of ℚ with the rational primes, with no multiplicity. -/
noncomputable section
open Filter Finset NumberField
open IsDedekindDomain (HeightOneSpectrum)
open scoped Classical symmDiff
namespace Intersective.Galois

def rationalSet (B : ℕ → Prop) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | B (Ideal.absNorm v.asIdeal)}

theorem primeCount_rat (B : ℕ → Prop) (x : ℝ) :
    TauCeti.primeCount ℚ (rationalSet B) x = (bandFromZero B x).card := by
  rw [TauCeti.primeCount_eq_card,bandFromZero,← TauCeti.image_absNorm_primesLE_rat,
    Finset.filter_image,Finset.card_image_of_injective _
      Rat.HeightOneSpectrum.absNorm_asIdeal_injective]
  rfl

/-- An eventual equivalence over rational primes changes at most a finite
number of prime ideals. -/
theorem finite_difference {B : ℕ → Prop} {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    (he : ∀ᶠ n : ℕ in atTop, ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Ideal.absNorm v.asIdeal = n → (B n ↔ v ∈ S)) :
    (symmDiff (rationalSet B) S).Finite := by
  obtain ⟨n₀,he⟩ := eventually_atTop.mp he
  refine (TauCeti.primesLE ℚ n₀).finite_toSet.subset ?_
  intro v hv
  apply (TauCeti.mem_normLE_natCast _).mpr
  by_contra! h
  have hn : n₀ ≤ Ideal.absNorm v.asIdeal := h.le
  have hh : v ∈ rationalSet B ↔ v ∈ S := he _ hn v rfl
  rcases hv with ⟨hb,hs⟩ | ⟨hs,hb⟩
  · exact hs (hh.mp hb)
  · exact hb (hh.mpr hs)

end Intersective.Galois
