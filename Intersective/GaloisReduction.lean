import Intersective.GaloisPrimitive
import Intersective.SeriesGalois

/-! # Detection by a polynomial modulo p for the proof of Lemma 10.3

A root of a monic polynomial over ℚₚ is integral. For sufficiently large
p, good reduction gives the converse by Hensel lifting. -/
noncomputable section
open Polynomial Filter
namespace Intersective.Galois

def HasRootMod (f : ℤ[X]) (p : ℕ) : Prop := ∃ x : ZMod p, aeval x f = 0

theorem padic_iff_mod {f : ℤ[X]} (hf : f.Monic) {p : ℕ} [Fact p.Prime]
    (hg : GoodReduction f p) : (∃ z : ℚ_[p], aeval z f = 0) ↔ HasRootMod f p := by
  constructor
  · rintro ⟨z,hz⟩
    have hl : IsUnit (f.leadingCoeff : ℤ_[p]) := by rw [hf.leadingCoeff,Int.cast_one]; exact isUnit_one
    obtain ⟨x,rfl⟩ := integral_root hl hz
    have hx : aeval x f = 0 := by
      apply (IsFractionRing.injective ℤ_[p] ℚ_[p])
      rw [← SeriesExpansion.aeval_hom,hz,map_zero]
    exact ⟨PadicInt.toZMod x,by rw [SeriesExpansion.aeval_hom,hx,map_zero]⟩
  · rintro ⟨x,hx⟩
    obtain ⟨z,_,hz,_⟩ := hg.lift x hx
    exact ⟨algebraMap ℤ_[p] ℚ_[p] z,by rw [SeriesExpansion.aeval_hom,hz,map_zero]⟩

/-- For all sufficiently large primes, a root modulo p detects symmetry at p. -/
theorem detection {h : ℤ[X]} (hn : h ≠ 0) :
    ∃ f : ℤ[X], f.Monic ∧ (f.map (algebraMap ℤ ℚ)).Separable ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], SymmetricAt h p ↔ HasRootMod f p := by
  obtain ⟨f,hf,hs,he⟩ := polynomial_exists h
  refine ⟨f,hf,hs,?_⟩
  filter_upwards [solvable_iff hn,good_reduction hf.ne_zero] with p hsym hg
  intro hp
  exact hsym.symm.trans ((he ℚ_[p]).trans (padic_iff_mod hf hg))

end Intersective.Galois
