import Intersective.SharpAssembly
import Intersective.GaloisDensity

/-! # Theorem 1(i). The lower bound without a log-log loss

We truncate the geometric choice of digit depth in Section 10 at
`m = Nat.log Q N + 1` and put the remaining mass on the uniform grid
of denominator `p^(m+1)`. Starting at level 1, `Sharp.rate p m 1 n`
tests divisibility by `p^2` through `p^(m+1)`. If every test succeeds,
that prime contributes zero decay. For each retained `1 ≤ n ≤ N`,
some prime in the band satisfies `¬ p^m ∣ n` since `Q^m > N`. Thus
`¬ p^(m+1) ∣ n` for that prime and its rate alone is at least
`1 / 2^m`. This suffices at time `2^m * log (2*N)`.

`Sharp.global_atom` constructs the positive Fourier symbol of the
compound Poisson law on the finite set of modes. `Sharp.comparison`
uses one sector comparison for all depths together, and
`Sharp.total_loss` estimates its cost. -/
noncomputable section
open Polynomial Filter Real
namespace Intersective

/-- Failure of series symmetry gives the sharp lower bound on the whole
integer image. The bad-prime input is supplied by the density theorem. -/
theorem sharp_lower_all {h : ℤ[X]} (hn : h ≠ 0) (hs : ¬SeriesSymmetry h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      exp (-C * (log N) ^ ((2:ℝ)/3)) ≤ delta (allValues h) N :=
  Sharp.lower_all (mt seriesSymmetry_iff.mpr hs) (Galois.bad_prime_input hn)

/-- Theorem 1(i), restricted to values at positive integer arguments.
The lower-bound argument itself does not need intersectivity. -/
theorem sharp_lower {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (_hi : Counting.IsIntersective h)
    (hs : ¬SeriesSymmetry h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      exp (-C * (log N) ^ ((2:ℝ)/3)) ≤ delta (values h) N := by
  have hn : h ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨C,hC,hbound⟩ := sharp_lower_all hn hs
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with N hN
  exact hN.trans (delta_mono (by
    rintro z ⟨hz,n,_,he⟩
    exact ⟨hz,n,he⟩) N)

end Intersective
