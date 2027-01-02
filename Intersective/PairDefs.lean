import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Appendices D and E. Pairs with opposite values modulo a prime -/

open Finset Polynomial
noncomputable section
namespace Intersective

variable {p : ℕ} [Fact p.Prime]

/-- The full zero set of h(X) + h(Y). -/
def allPairs (h : (ZMod p)[X]) : Finset (ZMod p × ZMod p) :=
  univ.filter fun z => h.eval z.1 + h.eval z.2 = 0

/-- The set Cₚ after removing pairs with a critical coordinate. -/
def pairSet (h : (ZMod p)[X]) : Finset (ZMod p × ZMod p) :=
  (allPairs h).filter fun z => h.derivative.eval z.1 * h.derivative.eval z.2 ≠ 0

theorem mem_allPairs {h : (ZMod p)[X]} {z : ZMod p × ZMod p} :
    z ∈ allPairs h ↔ h.eval z.1 + h.eval z.2 = 0 := by
  simp [allPairs]

theorem mem_pairSet {h : (ZMod p)[X]} {z : ZMod p × ZMod p} :
    z ∈ pairSet h ↔ h.eval z.1 + h.eval z.2 = 0 ∧
      h.derivative.eval z.1 * h.derivative.eval z.2 ≠ 0 := by
  rw [pairSet, mem_filter, mem_allPairs]

theorem mem_pairSet_map {h : ℤ[X]} {z : ZMod p × ZMod p} :
    z ∈ pairSet (h.map (algebraMap ℤ (ZMod p))) ↔
      aeval z.1 h + aeval z.2 h = 0 ∧
      aeval z.1 h.derivative * aeval z.2 h.derivative ≠ 0 := by
  rw [mem_pairSet, derivative_map]
  simp only [eval_map_algebraMap]

/-- The average in Appendix E. -/
def pairAverage (h : (ZMod p)[X]) (a : ZMod p) : ℂ :=
  (∑ z ∈ pairSet h, ZMod.stdAddChar (a * h.eval z.1)) / (pairSet h).card

end Intersective
