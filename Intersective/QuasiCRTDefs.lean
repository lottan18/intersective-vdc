import Intersective.Factors
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Padics.RingHoms
import Intersective.DivisorWeights
import Mathlib.Data.ZMod.QuotientRing

/-! # Section 5. The actual arithmetic progressions and complete sums

One and the same root is used at a given prime for all moduli.
The value at modulus zero is immaterial. In `quasiC` the factor 1/q
is included so the sum can be used directly with the circle criterion.
-/
noncomputable section
open Polynomial Finset
namespace Intersective

/-- Choose the root before choosing the modulus of the progression. -/
def quasiRoot (h : ℤ[X]) (hi : Counting.IsIntersective h) (p : ℕ) [Fact p.Prime] :
    ℤ_[p] := (Counting.padic_root hi p).choose

theorem quasiRoot_eval (h : ℤ[X]) (hi : Counting.IsIntersective h) (p : ℕ)
    [Fact p.Prime] : aeval (quasiRoot h hi p) h = 0 :=
  (Counting.padic_root hi p).choose_spec

/-- The tuple of reductions modulo the exact prime powers dividing v. -/
def quasiTuple (h : ℤ[X]) (hi : Counting.IsIntersective h) (v : ℕ)
    (p : v.primeFactors) : ZMod (p.val ^ v.factorization p.val) :=
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  PadicInt.toZModPow _ (quasiRoot h hi p.val)

/-- The unique representative in [0,v) with the prescribed reductions. -/
def quasiResidue (h : ℤ[X]) (hi : Counting.IsIntersective h) (v : ℕ) : ℕ :=
  if hv : v ≠ 0 then ((ZMod.equivPi v hv).symm (quasiTuple h hi v)).val else 0

/-- The complete sum on one progression. -/
def quasiT (h : ℤ[X]) (r v : ℕ) (a : ℤ) (q : ℕ) [NeZero q] : ℂ :=
  ∑ x : ZMod q, ZMod.stdAddChar ((a : ZMod q) * aeval ((r : ZMod q) + v*x) h)

/-- The inverse divisor weights associated with d^(-σ). -/
def quasiWeight (V : ℕ) (σ : ℝ) := divisorWeight V (fun d => (d : ℝ)^(-σ))

/-- Normalized complete sum after averaging over the progressions. -/
def quasiC (h : ℤ[X]) (hi : Counting.IsIntersective h) (V : ℕ) (σ : ℝ)
    (a : ℤ) (q : ℕ) [NeZero q] : ℂ :=
  (∑ v ∈ Icc 1 V, (quasiWeight V σ v : ℂ) * quasiT h (quasiResidue h hi v) v a q) / q

theorem quasiResidue_lt (h : ℤ[X]) (hi : Counting.IsIntersective h)
    {v : ℕ} (hv : 0 < v) : quasiResidue h hi v < v := by
  let : NeZero v := ⟨hv.ne'⟩
  rw [quasiResidue, dite_eq_left hv.ne']
  exact ZMod.val_lt _

end Intersective
