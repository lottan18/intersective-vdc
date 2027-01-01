import Intersective.SeriesCounting

/-! # Theorem 3 · The density of squarefree intersective polynomials (§8) -/
noncomputable section
open Filter Polynomial Real
open scoped Classical
namespace Intersective.Paper

theorem theorem_3 (k : ℕ) (hk : 2 ≤ k) :
    (fun H : ℝ => ((Counting.simpleFamily k ⌊H⌋₊).card : ℝ) /
      (Counting.family k ⌊H⌋₊).card - 1) =O[atTop] (fun H : ℝ => 1 / H) :=
  Counting.squarefree_density k hk

end Intersective.Paper
