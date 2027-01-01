import Mathlib.Analysis.Fourier.ZMod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # Appendix A. The smoothed sum on one progression

We include the common difference in the sum as in the manuscript.
The integral uses the leading monomial and the same positive sign as the
standard additive character.
-/

noncomputable section
open Polynomial MeasureTheory Finset

namespace Intersective

def quasiPhase (x : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * x) * Complex.I)

def quasiSmooth (k : ℕ) (H t : ℝ) : ℝ := Real.exp (-((t/H)^k))

def quasiSum (h : ℤ[X]) (r v n₀ X : ℕ) (H θ : ℝ) : ℂ :=
  (v:ℂ) * ∑ n ∈ Icc n₀ X with n % v = r,
    (quasiSmooth h.natDegree H n : ℂ) * quasiPhase (θ * ((h.eval (n : ℤ) : ℤ) : ℝ))

def quasiKernel (h : ℤ[X]) (H η t : ℝ) : ℂ :=
  (quasiSmooth h.natDegree H t : ℂ) * quasiPhase (η * (h.leadingCoeff : ℝ) * t^h.natDegree)

def quasiIntegral (h : ℤ[X]) (H η : ℝ) : ℂ :=
  ∫ t in Set.Ioi 0, quasiKernel h H η t

@[simp] theorem norm_quasiPhase (x : ℝ) : ‖quasiPhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem quasiPhase_add (x y : ℝ) : quasiPhase (x+y) = quasiPhase x * quasiPhase y := by
  simp only [quasiPhase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem quasiPhase_zero : quasiPhase 0 = 1 := by simp [quasiPhase]

theorem quasiPhase_re (x : ℝ) : (quasiPhase x).re = Real.cos (2 * Real.pi * x) :=
  Complex.exp_ofReal_mul_I_re _

theorem quasiSmooth_pos (k : ℕ) (H t : ℝ) : 0 < quasiSmooth k H t := Real.exp_pos _

theorem quasiSmooth_le_one {k : ℕ} {H t : ℝ} (hH : 0 < H) (ht : 0 ≤ t) :
    quasiSmooth k H t ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

@[simp] theorem norm_quasiKernel (h : ℤ[X]) (H η t : ℝ) :
    ‖quasiKernel h H η t‖ = quasiSmooth h.natDegree H t := by
  simp [quasiKernel, abs_of_pos (quasiSmooth_pos _ _ _)]

theorem continuous_quasiKernel (h : ℤ[X]) (H η : ℝ) : Continuous (quasiKernel h H η) := by
  unfold quasiKernel quasiPhase quasiSmooth
  fun_prop

end Intersective
