import Intersective.PrimeAnalytic

/-! # Appendix B. The error in one residue class -/
noncomputable section
open Finset
namespace Intersective.Shifted

/-- The main term occurs only at a unit. The function is defined on
all of ℤ/Mℤ, including classes containing a prime divisor of M. -/
def residueError {M : ℕ} [NeZero M] (N : ℕ) (H η : ℝ) (u : ZMod M) : ℂ :=
  (∑ n ∈ range (N+1) with ((n:ℕ) : ZMod M) = u, term H η n) -
    (if IsUnit u then integral H η / (M.totient : ℂ) else 0)

end Intersective.Shifted
