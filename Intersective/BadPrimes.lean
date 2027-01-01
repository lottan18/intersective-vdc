import Intersective.DigitSystems
import Intersective.DensityBand
import Intersective.Results

/-! Appendix F. Precise remaining inputs for the general lower bound. -/
open Filter Polynomial Asymptotics
namespace Intersective

/-- Good reduction and the two uses of lifting in Appendix F.
The quantifier over primes excludes a fixed initial interval. -/
def LiftingInput (h : ℤ[X]) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], CosetDescription h p ∧
    (SymmetricAt h p ↔ ∃ x ∈ firstDigits h p, -x ∈ firstDigits h p)

/-- Specialization of the Frobenian set and prime number theorems needed here.
The prime condition prevents infinitude coming solely from composite indices. -/
def SerreInput (h : ℤ[X]) : Prop :=
  ∀ B : ℕ → Prop, (∀ p, B p → p.Prime) → {p | B p}.Infinite →
    (∀ᶠ p : ℕ in atTop, p.Prime → (B p ↔ ¬Soluble h p)) →
    ∃ d : ℝ, 0 < d ∧ (fun y : ℝ => ((bandFromZero B y).card : ℝ)) ~[atTop]
      (fun y => d * y / Real.log y)

theorem bad_primes {h : ℤ[X]} (lifted : LiftingInput h) (serre : SerreInput h) :
    BadPrimeInput h where
  digits := by
    filter_upwards [lifted] with p hp
    rintro ⟨hp',hn⟩
    exact ⟨fun x hx hneg => hn (hp.2.mpr ⟨x,hx,hneg⟩), coset_stable hp.1⟩
  density := by
    intro hs
    refine density_band (serre (IsBad h) (fun p ⟨hp,_⟩ => hp.out) (infinite_bad_primes hs) ?_)
    filter_upwards [lifted] with p hp
    intro hprime
    let _ : Fact p.Prime := ⟨hprime⟩
    have he := hp.2.trans (soluble_iff_opposites hp.1).symm
    exact ⟨fun ⟨_,hn⟩ hsol => hn (he.mpr hsol), fun hn => ⟨⟨hprime⟩,fun hs => hn (he.mp hs)⟩⟩

theorem classification_of_inputs {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (upper : PowerArcInputs h)
    (lifted : LiftingInput h) (serre : SerreInput h) :
    StrongVdC h ↔ Symmetry h :=
  classification hk hi upper (bad_primes lifted serre)

end Intersective
