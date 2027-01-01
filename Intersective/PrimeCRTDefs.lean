import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree

/-!
# Section 10.1. Weights and complete sums for shifted primes

The weight is extended by zero at the two excluded parameters. At 2
the two excluded parameters agree, so this prime has its own formula.
The normalized complete sum uses the units modulo lcm(v,q), as in
the principal character calculation in the appendix.
-/

noncomputable section
open Finset
namespace Intersective.Shifted

/-- Weight of the pair (1+t,1−t) modulo s, for prime s. -/
def w (s : ℕ) (t : ZMod s) : ℝ :=
  if s = 2 then if t = 0 then 1 else 0
  else if t = 0 then 3 / (s : ℝ)
  else if t = 1 ∨ t = -1 then 0 else 1 / (s : ℝ)

/-- The factor obtained by multiplying the weight by the number of units. -/
def Umod (s : ℕ) (t : ZMod s) : ℝ := ((s : ℝ) - 1) * w s t

/-- Application to a nonnegative shifted integer m. -/
def U (s m : ℕ) : ℝ := Umod s (m : ZMod s)

@[simp] theorem U_eq_mod (s m : ℕ) : U s (m % s) = U s m := by
  simp [U, ZMod.natCast_mod]

@[simp] theorem U_two_zero : U 2 0 = 1 := by norm_num [U, Umod, w]

/-- Uniform average on the reduced residue classes. -/
def unitMean (M : ℕ) (f : ZMod M → ℂ) : ℂ :=
  if h : M = 0 then 0 else
  letI : NeZero M := ⟨h⟩
  (∑ y : (ZMod M)ˣ, f (y : ZMod M)) / (M.totient : ℂ)

theorem unitMean_eq_sum (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    unitMean M f = (∑ y : (ZMod M)ˣ, f (y : ZMod M)) / (M.totient : ℂ) := by
  simp [unitMean, NeZero.ne M]

/-- The additive character at a/q, for q positive. -/
def phase (a : ℤ) (q : ℕ) (t : ZMod q) : ℂ :=
  if h : q = 0 then 0 else
  letI : NeZero q := ⟨h⟩
  ZMod.stdAddChar ((a : ZMod q) * t)

theorem phase_eq (a : ℤ) (q : ℕ) [NeZero q] (t : ZMod q) :
    phase a q t = ZMod.stdAddChar ((a : ZMod q) * t) := by
  simp [phase, NeZero.ne q]

/-- A product of local factors against the additive character of y−1. -/
def coeff (W : (s : ℕ) → ZMod s → ℝ) (a : ℤ) (q d : ℕ) : ℂ :=
  unitMean (d.lcm q) fun y =>
    (∏ s ∈ d.primeFactors, (W s (ZMod.cast (y - 1)) : ℂ)) *
      phase a q (ZMod.cast (y - 1))

/-- The normalized complete sum for the weighted progressions. -/
def T (a : ℤ) (q v : ℕ) : ℂ := coeff Umod a q v

/-- The principal coefficient of the summand indexed by d in the appendix. -/
def principal (a : ℤ) (q d : ℕ) : ℂ := coeff (fun s t => Umod s t - 1) a q d

end Intersective.Shifted
