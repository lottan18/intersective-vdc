import Intersective.SquareLower
import Intersective.Witness
import Mathlib.Analysis.Fourier.AddCircle

/-!
# The remark after the square lower bound in Section 10

Integrate the witness against a probability measure on the circle.
If the Fourier coefficients at its frequencies vanish, the integral is
the constant term. The atom at the origin gives the indicated lower bound.
-/
noncomputable section
open Finset MeasureTheory
namespace Intersective.SquareDual

def coeff (μ : Measure UnitAddCircle) (m : ℕ) : ℂ := ∫ x, AddCircle.fourier (m:ℤ) x ∂μ

def poly (S : Finset ℕ) (f : ℕ → ℕ) (a : ℕ → ℝ) (a₀ : ℝ) (x : UnitAddCircle) : ℝ :=
  a₀ + ∑ n ∈ S, a n * (AddCircle.fourier (f n:ℤ) x).re

theorem fourier_wave (m : ℕ) (x : ℝ) : AddCircle.fourier (m:ℤ) (x : UnitAddCircle) = wave m x := by
  rw [AddCircle.fourier_coe_apply,wave]
  congr 1
  push_cast
  ring

theorem poly_coe (S : Finset ℕ) (f : ℕ → ℕ) (a : ℕ → ℝ) (a₀ x : ℝ) :
    poly S f a a₀ (x : UnitAddCircle) = cosineSum S f a a₀ x := by
  simp only [poly,fourier_wave,wave_re,cosineSum]

variable (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]

private theorem integrable_char (m : ℕ) :
    Integrable (fun x : UnitAddCircle => AddCircle.fourier (m:ℤ) x) μ :=
  (AddCircle.fourier (m:ℤ)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_term (a : ℝ) (m : ℕ) :
    Integrable (fun x : UnitAddCircle => a * (AddCircle.fourier (m:ℤ) x).re) μ :=
  (integrable_char μ m).re.const_mul a

theorem integral_poly (S : Finset ℕ) (f : ℕ → ℕ) (a : ℕ → ℝ) (a₀ : ℝ) :
    (∫ x, poly S f a a₀ x ∂μ) = a₀ + ∑ n ∈ S, a n * (coeff μ (f n)).re := by
  let F := fun n (x : UnitAddCircle) => a n * (AddCircle.fourier (f n:ℤ) x).re
  have hi (n : ℕ) (_ : n ∈ S) : Integrable (F n) μ := integrable_term μ (a n) (f n)
  rw [show poly S f a a₀ = fun x => a₀ + ∑ n ∈ S, F n x from rfl,
    integral_add (integrable_const _) (integrable_finsetSum S hi), integral_const,
    probReal_univ,one_smul,integral_finsetSum S hi]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  unfold F
  rw [integral_const_mul]
  exact congrArg (a n * ·) (Complex.reCLM.integral_comp_comm (integrable_char μ (f n)))

theorem atom_le_integral {S : Finset ℕ} {f : ℕ → ℕ} {a : ℕ → ℝ} {a₀ : ℝ}
    (hn : ∀ x, 0 ≤ cosineSum S f a a₀ x) (hz : cosineSum S f a a₀ 0 = 1) :
    μ.real {0} ≤ ∫ x, poly S f a a₀ x ∂μ := by
  have hi : Integrable (poly S f a a₀) μ :=
    (integrable_const _).add (integrable_finsetSum S (fun n _ => integrable_term μ (a n) (f n)))
  have hmeas : MeasurableSet ({0} : Set UnitAddCircle) := measurableSet_singleton _
  rw [← integral_indicator_one hmeas]
  apply integral_mono ((integrable_const (1:ℝ)).indicator hmeas) hi
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Set.indicator_of_mem (Set.mem_singleton _)]
    have he := poly_coe S f a a₀ 0
    rw [hz] at he
    simpa using he.ge
  rw [Set.indicator_of_notMem (show x ∉ ({0} : Set UnitAddCircle) from hx)]
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact (hn t).trans_eq (poly_coe S f a a₀ t).symm

theorem weak_duality {S : Finset ℕ} {f : ℕ → ℕ} {a : ℕ → ℝ} {a₀ : ℝ}
    (hn : ∀ x, 0 ≤ cosineSum S f a a₀ x) (hz : cosineSum S f a a₀ 0 = 1)
    (hμ : ∀ n ∈ S, coeff μ (f n) = 0) :
    (∫ x, poly S f a a₀ x ∂μ) = a₀ ∧ μ.real {0} ≤ a₀ := by
  have he : (∫ x, poly S f a a₀ x ∂μ) = a₀ := by
    rw [integral_poly, sum_eq_zero (fun n h => by simp [hμ n h]), add_zero]
  exact ⟨he,(atom_le_integral μ hn hz).trans_eq he⟩

/-- The inequality displayed in the remark, for an arbitrary measure
with the X prescribed Fourier coefficients equal to zero. -/
theorem squares {X : ℕ} {a : ℕ → ℝ} {a₀ : ℝ} (hw : Squares.IsSquareWitness X a₀ a)
    (hμ : ∀ n ∈ Icc 1 X, coeff μ (n^2) = 0) :
    (∫ x, poly (Icc 1 X) (fun n => n^2) a a₀ x ∂μ) = a₀ ∧ μ.real {0} ≤ a₀ := by
  refine weak_duality μ ?_ ?_ hμ
  · intro x
    rw [square_eq_cosine]
    exact hw.1 x
  · rw [square_eq_cosine]
    exact hw.2

theorem atom_le_delta {F : Set ℤ} {N : ℕ} (hμ : ∀ n ∈ freqs F N, coeff μ n = 0) :
    μ.real {0} ≤ delta F N :=
  le_delta fun _ _ hw => (weak_duality μ hw.1 hw.2 hμ).2

end Intersective.SquareDual
