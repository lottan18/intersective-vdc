import Intersective.PrimeBHWave

/-! # Abel summation against e(ηt) in the explicit formula

Partial sums start at zero. The explicit formula is applied on [2,X],
so the first two terms are separated before partial summation.
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical
namespace Intersective.Shifted.BH

variable {M k : ℕ} {X : ℝ}

def Λχ (χ : DirichletCharacter ℂ M) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n:ℂ) * χ n

def A (χ : DirichletCharacter ℂ M) (x : ℝ) : ℂ := ∑ n ∈ Icc 0 ⌊x⌋₊, Λχ χ n
def P (χ : DirichletCharacter ℂ M) (x : ℝ) : ℂ := if χ = 1 then (x:ℂ) else 0
def Z (ρ : Fin k → ℂ) (x : ℝ) : ℂ := ∑ i, zeroPower (ρ i) x
def D (χ : DirichletCharacter ℂ M) (ρ : Fin k → ℂ) (x : ℝ) : ℂ :=
  A χ x - P χ x + Z ρ x

def twist' (η x : ℝ) : ℂ := twist η x * (Complex.I * ω η)

theorem twist'_cont (η : ℝ) : Continuous (twist' η) :=
  (twist_cont η).mul continuous_const

@[simp] theorem twist'_norm (η x : ℝ) : ‖twist' η x‖ = |ω η| := by
  rw [twist', norm_mul, twist_norm, one_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

def abel (η X : ℝ) (f : ℝ → ℂ) : ℂ :=
  twist η X * f X - twist η 2 * f 2 - ∫ x in (2:ℝ)..X, twist' η x * f x

theorem abel_A (χ : DirichletCharacter ℂ M) (η : ℝ) (hX : 2 ≤ X) :
    abel η X (A χ) = rawPartial χ η X - rawPartial χ η 2 := by
  have hder : deriv (twist η) = twist' η := funext fun x => (twist_deriv η x).deriv
  have h := sum_mul_eq_sub_sub_integral_mul (f := twist η) (Λχ χ) (by norm_num : (0:ℝ) ≤ 2) hX
    (fun x _ => (twist_deriv η x).differentiableAt)
    (by rw [hder]; exact (twist'_cont η).integrableOn_Icc)
  have hfloor := Nat.floor_le_floor hX
  have hu : Icc 0 ⌊X⌋₊ = Ioc ⌊(2:ℝ)⌋₊ ⌊X⌋₊ ∪ Icc 0 ⌊(2:ℝ)⌋₊ := by
    ext n
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hd : Disjoint (Ioc ⌊(2:ℝ)⌋₊ ⌊X⌋₊) (Icc 0 ⌊(2:ℝ)⌋₊) := by
    refine disjoint_left.mpr fun n hn hn' => ?_
    exact (mem_Ioc.mp hn).1.not_ge (mem_Icc.mp hn').2
  rw [hder] at h
  have he : (∑ k ∈ Ioc ⌊(2:ℝ)⌋₊ ⌊X⌋₊, twist η k * Λχ χ k) = abel η X (A χ) := by
    rw [abel, intervalIntegral.integral_of_le hX]
    exact h
  rw [← he, rawPartial, rawPartial, hu, sum_union hd, add_sub_cancel_right]
  exact sum_congr rfl fun n _ => mul_comm _ _

theorem abel_P (χ : DirichletCharacter ℂ M) (η : ℝ) (X : ℝ) :
    abel η X (P χ) = rawIntegral χ η X - rawIntegral χ η 2 := by
  by_cases hc : χ = 1
  · have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (2:ℝ)) (b := X) (u := twist η) (u' := twist' η)
      (v := fun t => (t:ℂ)) (v' := fun _ => 1)
      (fun x _ => twist_deriv η x)
      (fun x _ => by simpa using (hasDerivAt_id' x).ofReal_comp)
      ((twist'_cont η).intervalIntegrable _ _) intervalIntegrable_const
    simp only [mul_one] at hh
    simp only [abel, P, rawIntegral, ite_eq_left hc, Complex.ofReal_ofNat] at *
    rw [← hh]
    have he := intervalIntegral.integral_add_adjacent_intervals
      ((twist_cont η).intervalIntegrable (μ := volume) 1 2)
      ((twist_cont η).intervalIntegrable 2 X)
    exact eq_sub_of_add_eq' he
  · simp [abel, P, rawIntegral, hc]

private theorem abel_zeroPower {ρ : ℂ} (hρ : ρ.re = 1/2) (η : ℝ) (hX : 2 ≤ X) :
    abel η X (zeroPower ρ) = zeroIntegral η ρ X := by
  have hi : IntervalIntegrable (fun x : ℝ => (x:ℂ)^ρ / x) volume 2 X := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hp := pos_of_mem (by norm_num) hX hx
    exact ((hasDerivAt_ofReal_cpow_const hp.ne' (rho_ne_zero hρ)).continuousAt.div
      Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr hp.ne')).continuousWithinAt
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := twist η) (u' := twist' η) (v := zeroPower ρ)
    (fun x _ => twist_deriv η x)
    (fun x hx => zeroPower_deriv hρ (pos_of_mem (by norm_num) hX hx))
    ((twist'_cont η).intervalIntegrable _ _) hi
  simp only [← mul_div_assoc] at hh
  exact hh.symm

private theorem zeroPower_int {ρ : ℂ} (hρ : ρ.re = 1/2) (η : ℝ) (hX : 2 ≤ X) :
    IntervalIntegrable (fun x => twist' η x * zeroPower ρ x) volume 2 X := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  exact ((twist'_cont η).continuousAt.mul
    (zeroPower_deriv hρ (pos_of_mem (by norm_num) hX hx)).continuousAt).continuousWithinAt

theorem abel_Z (ρ : Fin k → ℂ) (hρ : ∀ i, (ρ i).re = 1/2) (η : ℝ) (hX : 2 ≤ X) :
    abel η X (Z ρ) = ∑ i, zeroIntegral η (ρ i) X := by
  have hh := intervalIntegral.integral_finsetSum
    (s := univ) (f := fun i x => twist' η x * zeroPower (ρ i) x)
    (fun i _ => zeroPower_int (hρ i) η hX)
  simp only [abel, Z, mul_sum, hh, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => abel_zeroPower (hρ i) η hX

theorem abel_D (χ : DirichletCharacter ℂ M) (ρ : Fin k → ℂ) (hρ : ∀ i, (ρ i).re = 1/2)
    (η : ℝ) (hX : 2 ≤ X) :
    abel η X (D χ ρ) = abel η X (A χ) - abel η X (P χ) + abel η X (Z ρ) := by
  have h₁ : IntervalIntegrable (fun x => twist' η x * A χ x) volume 2 X := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hX).mpr
    exact integrableOn_mul_sum_Icc (Λχ χ) (by norm_num) (twist'_cont η).integrableOn_Icc
  have h₂ : IntervalIntegrable (fun x => twist' η x * P χ x) volume 2 X := by
    by_cases hc : χ = 1
    · simp only [P, ite_eq_left hc]
      exact ((twist'_cont η).mul Complex.continuous_ofReal).intervalIntegrable _ _
    · simp [P,hc]
  have h₃ : IntervalIntegrable (fun x => twist' η x * Z ρ x) volume 2 X := by
    have he : (fun x => twist' η x * Z ρ x) =
        ∑ i, fun x => twist' η x * zeroPower (ρ i) x := by
      funext x
      rw [Finset.sum_apply, Z, mul_sum]
    rw [he]
    exact IntervalIntegrable.sum _ (fun i _ => zeroPower_int (hρ i) η hX)
  simp only [abel, D, mul_add, mul_sub]
  rw [intervalIntegral.integral_add (h₁.sub h₂) h₃, intervalIntegral.integral_sub h₁ h₂]
  ring


theorem abel_error_bound (η : ℝ) (hX : 2 ≤ X) (f : ℝ → ℂ) {E : ℝ}
    (h : ∀ x : ℝ, 2 ≤ x → x ≤ X → ‖f x‖ ≤ E) :
    ‖abel η X f‖ ≤ (2 + X * |ω η|) * E := by
  have h₀ := (norm_nonneg _).trans (h 2 le_rfl hX)
  have hi : ‖∫ x in (2:ℝ)..X, twist' η x * f x‖ ≤ (|ω η| * E) * X := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := |ω η| * E) _).trans
    · rw [abs_of_nonneg (sub_nonneg.mpr hX)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · intro t ht
      rw [Set.uIoc_of_le hX] at ht
      rw [norm_mul, twist'_norm]
      exact mul_le_mul_of_nonneg_left (h t ht.1.le ht.2) (abs_nonneg _)
  rw [abel]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) hi).trans
  rw [norm_mul, norm_mul, twist_norm, twist_norm, one_mul, one_mul]
  exact (add_le_add (add_le_add (h X hX le_rfl) (h 2 le_rfl hX)) le_rfl).trans_eq (by ring)

theorem abel_raw_error (χ : DirichletCharacter ℂ M) (ρ : Fin k → ℂ)
    (hρ : ∀ i, (ρ i).re = 1/2) (η : ℝ) (hX : 2 ≤ X) {E : ℝ}
    (h : ∀ x : ℝ, 2 ≤ x → x ≤ X → ‖D χ ρ x‖ ≤ E) :
    ‖rawPartial χ η X - rawIntegral χ η X‖ ≤
      (2 + X * |ω η|) * E + ‖rawPartial χ η 2 - rawIntegral χ η 2‖ +
        ‖∑ i, zeroIntegral η (ρ i) X‖ := by
  have he : rawPartial χ η X - rawIntegral χ η X =
      abel η X (D χ ρ) + (rawPartial χ η 2 - rawIntegral χ η 2) -
        ∑ i, zeroIntegral η (ρ i) X := by
    rw [abel_D χ ρ hρ η hX, abel_A χ η hX, abel_P, abel_Z ρ hρ η hX]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  exact add_le_add ((norm_add_le _ _).trans
    (add_le_add (abel_error_bound η hX _ h) le_rfl)) le_rfl

end Intersective.Shifted.BH
