import Intersective.QuasiCRTDefs
import Intersective.QuasiMajorDefs

/-! # The cutoffs and weighted sum of Sections 4 and 5

X, V and H are real parameters. Integer parts appear only at the
endpoints of finite sums and in the divisor weights.
-/
noncomputable section
open Polynomial Finset Real
namespace Intersective

def quasiX (h : ℤ[X]) (N : ℕ) : ℝ :=
  ((N:ℝ) / (2 * h.leadingCoeff)) ^ (1 / (h.natDegree:ℝ))

def quasiV (k : ℕ) (X : ℝ) : ℝ := X ^ (1 / (2 * (k:ℝ) * (2 * k - 1)))

def quasiH (k : ℕ) (X L : ℝ) : ℝ := X / L ^ (2 / (k:ℝ))

def quasiErr (k : ℕ) (X : ℝ) : ℝ := X ^ (-(1/(8*(k:ℝ)^2)))

def quasiB (h : ℤ[X]) (hi : Counting.IsIntersective h) (n₀ : ℕ) (V σ X H θ : ℝ) : ℂ :=
  ∑ v ∈ Icc 1 ⌊V⌋₊, (quasiWeight ⌊V⌋₊ σ v : ℂ) *
    quasiSum h (quasiResidue h hi v) v n₀ ⌊X⌋₊ H θ

theorem quasiWeight_one {V : ℕ} (hV : 0 < V) (σ : ℝ) :
    (∑ v ∈ Icc 1 V, quasiWeight V σ v) = 1 :=
  divisorWeight_one hV (by simp)

theorem quasiWeight_bound {V v : ℕ} (hv : 0 < v) {σ : ℝ} (hσ : 0 ≤ σ) :
    |quasiWeight V σ v| ≤ (V:ℝ) / v := by
  apply divisorWeight_bound _ hv
  intro d hd
  exact ⟨by positivity, rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hd) (neg_nonpos.mpr hσ)⟩

end Intersective
