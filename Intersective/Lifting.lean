import Intersective.BadPrimes
import Intersective.GoodReduction
import Intersective.Opposite
import Intersective.Cosets

/-! Lemmas 10.1–10.3. Lift the local roots and reduce the density
estimate to the distribution of primes for finite polynomial systems. -/
open Filter Polynomial Real
namespace Intersective

theorem lifting {h : ℤ[X]} (hn : h ≠ 0) : LiftingInput h := by
  filter_upwards [good_reduction hn, eventually_gt_atTop h.natDegree] with p hg hk
  intro hp
  have hd := coset_description (p := p) hg
  exact ⟨hd,symmetry_iff_opposite hg hd hk⟩

theorem bad_iff_no_opposites {h : ℤ[X]} (hn : h ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      IsBad h p ↔ ∀ x ∈ firstDigits h p, -x ∉ firstDigits h p := by
  filter_upwards [lifting hn] with p hL
  intro hp
  exact ⟨fun ⟨_,hbad⟩ x hx hneg => hbad (hL.2.mpr ⟨x,hx,hneg⟩),
    fun hh => ⟨hp,fun hs => by obtain ⟨x,hx,hneg⟩ := hL.2.mp hs; exact hh x hx hneg⟩⟩

theorem digit_invariance {h : ℤ[X]} (hn : h ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ b : ZMod p, b ≠ 0 → ∀ x,
      b ^ digitExponent h.natDegree * x ∈ firstDigits h p ↔ x ∈ firstDigits h p := by
  filter_upwards [lifting hn] with p hL
  intro hp
  exact coset_stable hL.1

theorem bad_iff_insoluble {h : ℤ[X]} (hn : h ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → (IsBad h p ↔ ¬Soluble h p) := by
  filter_upwards [lifting hn] with p hL
  intro hp
  let _ : Fact p.Prime := ⟨hp⟩
  have he := hL.2.trans (soluble_iff_opposites hL.1).symm
  exact ⟨fun ⟨_,hn⟩ hsol => hn (he.mpr hsol), fun hn => ⟨⟨hp⟩,fun hs => hn (he.mp hs)⟩⟩

theorem lower_of_serre {h : ℤ[X]} (hn : h ≠ 0) (hs : ¬Symmetry h) (serre : SerreInput h) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, exp (-B * lowerScale N) ≤ delta (values h) N :=
  general_lower hs (bad_primes (lifting hn) serre)

end Intersective
