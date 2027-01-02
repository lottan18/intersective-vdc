import Intersective.PrimeParameters
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # An unsmoothed estimate for the proof of (7) in Appendix B

`BakerHarman` states precisely the estimate used for the ordinary
von Mangoldt function. This file declares no axioms. In particular the
implication from GRH to the estimate is not built into the definitions.
-/

noncomputable section
open Finset Filter Real
open scoped Classical
namespace Intersective.Shifted

variable {M : ℕ}

def rawTerm (χ : DirichletCharacter ℂ M) (η : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * quasiPhase (η*n)

def rawPartial (χ : DirichletCharacter ℂ M) (η X : ℝ) : ℂ :=
  ∑ n ∈ Icc 0 ⌊X⌋₊, rawTerm χ η n

def rawIntegral (χ : DirichletCharacter ℂ M) (η X : ℝ) : ℂ :=
  if χ = 1 then ∫ t in (1:ℝ)..X, quasiPhase (η*t) else 0

/-- The Baker–Harman bound used to derive (7) by partial summation. -/
def BakerHarman : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 0 < M →
    (M:ℝ) ≤ (N:ℝ)^(2/3:ℝ) → ∀ η : ℝ, |η| ≤ (N:ℝ)^(-(1/2:ℝ)) →
    ∀ χ : DirichletCharacter ℂ M, ∀ X : ℝ, (N:ℝ)^(2/3:ℝ) ≤ X → X ≤ N →
    ‖rawPartial χ η X - rawIntegral χ η X‖ ≤
      C * (Real.sqrt X + X * Real.sqrt |η|) * (Real.log X)^2

/-- The weight in the partial summation, with the common rotation
e(−η) included. -/
def damping (H η t : ℝ) : ℂ := (Real.exp (-t/H) : ℂ) * quasiPhase (-η)

def damped (N : ℕ) (H η : ℝ) (χ : DirichletCharacter ℂ M) : ℂ :=
  ∑ n ∈ range (N+1), damping H η n * rawTerm χ η n

def dampedIntegral (H η N : ℝ) : ℂ :=
  ∫ t in (1:ℝ)..N, damping H η t * quasiPhase (η*t)

theorem damping_norm (H η t : ℝ) : ‖damping H η t‖ = exp (-t/H) := by
  simp only [damping, norm_mul, norm_quasiPhase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (exp_pos _)]

theorem damping_le_one {H t : ℝ} (hH : 0 < H) (η : ℝ) (ht : 0 ≤ t) :
    ‖damping H η t‖ ≤ 1 := by
  rw [damping_norm, exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (div_nonneg ht hH.le)

theorem rawTerm_zero (χ : DirichletCharacter ℂ M) (η : ℝ) : rawTerm χ η 0 = 0 := by
  simp [rawTerm]

theorem rawTerm_norm (χ : DirichletCharacter ℂ M) (η : ℝ) (n : ℕ) :
    ‖rawTerm χ η n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  rw [rawTerm, norm_mul, norm_quasiPhase, mul_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)

/-- Trivial bound up to the cutoff N^(2/3). -/
theorem rawPartial_bound (χ : DirichletCharacter ℂ M) (η : ℝ) {X N : ℝ}
    (hX : 1 ≤ X) (hXN : X ≤ N) :
    ‖rawPartial χ η X‖ ≤ 2 * X * log N := by
  have hlog : 0 ≤ log N := log_nonneg (hX.trans hXN)
  rw [rawPartial, ← Nat.range_succ_eq_Icc_zero]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ range (⌊X⌋₊+1), log N := by
      refine sum_le_sum fun n hn => ?_
      rcases Nat.eq_zero_or_pos n with h | h
      · subst n
        rw [rawTerm_zero, norm_zero]
        exact hlog
      · apply (rawTerm_norm χ η n).trans
        apply ArithmeticFunction.vonMangoldt_le_log.trans
        apply Real.log_le_log (Nat.cast_pos.mpr h)
        exact ((Nat.le_floor_iff (by linarith : 0 ≤ X)).mp
          (Nat.lt_succ_iff.mp (mem_range.mp hn))).trans hXN
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le (by linarith : 0 ≤ X)]) hlog

theorem rawIntegral_bound (χ : DirichletCharacter ℂ M) (η : ℝ) {X : ℝ}
    (hX : 1 ≤ X) : ‖rawIntegral χ η X‖ ≤ X := by
  rw [rawIntegral]
  split
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => quasiPhase (η*t)) (a := (1:ℝ)) (b := X)
      (fun t _ => (norm_quasiPhase _).le)
    rw [abs_of_nonneg (sub_nonneg.mpr hX)] at h
    exact h.trans (by linarith)
  · rw [norm_zero]
    linarith

theorem rawError_small (χ : DirichletCharacter ℂ M) (η : ℝ) {X L N : ℝ}
    (hX : 1 ≤ X) (hXL : X ≤ L) (hLN : L ≤ N) (hlog : 1 ≤ log N) :
    ‖rawPartial χ η X - rawIntegral χ η X‖ ≤ 3 * L * log N := by
  have h := (norm_sub_le _ _).trans
    (add_le_add (rawPartial_bound χ η hX (hXL.trans hLN)) (rawIntegral_bound χ η hX))
  apply h.trans
  nlinarith

theorem rawError_large (χ : DirichletCharacter ℂ M) (η : ℝ) {X C N : ℝ}
    (hX : 1 ≤ X) (hXN : X ≤ N) (hC : 0 ≤ C)
    (h : ‖rawPartial χ η X - rawIntegral χ η X‖ ≤
      C * (Real.sqrt X + X * Real.sqrt |η|) * (Real.log X)^2) :
    ‖rawPartial χ η X - rawIntegral χ η X‖ ≤
      C * (Real.sqrt N + N * Real.sqrt |η|) * (Real.log N)^2 := by
  have hX' : 0 < X := by linarith
  have hl := Real.log_nonneg hX
  have hn := hX'.trans_le hXN
  apply h.trans
  gcongr

end Intersective.Shifted
