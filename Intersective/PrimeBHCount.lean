import Intersective.PrimeBHStationary
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Summing the zero kernels in bands of length one

The possible stationary range uses a sum of j^(−1/2) up to 4πX|η|.
The remaining bands contribute a harmonic sum.
-/

noncomputable section
open Finset Real
namespace Intersective.Shifted.BH

private theorem inv_sum (N : ℕ) :
    (∑ j ∈ range (N+1), (j:ℝ)⁻¹) ≤ 1 + log N := by
  rw [sum_range_succ']
  have h := harmonic_le_one_add_log N
  simp only [harmonic] at h
  push_cast at h
  simpa using h

private theorem sqrt_inv_step (n : ℕ) :
    (Real.sqrt (n+1:ℕ))⁻¹ ≤ 2 * Real.sqrt (n+1:ℕ) - 2 * Real.sqrt n := by
  have h : 0 < ((n+1:ℕ):ℝ) := by positivity
  rw [← one_div, div_le_iff₀ (by positivity)]
  have h₁ := Real.sq_sqrt h.le
  have h₂ := Real.sq_sqrt (Nat.cast_nonneg n)
  push_cast at *
  nlinarith [sq_nonneg (Real.sqrt ((n:ℝ)+1) - Real.sqrt n)]

private theorem sqrt_inv_sum (N : ℕ) :
    (∑ j ∈ range (N+1), (Real.sqrt j)⁻¹) ≤ 2 * Real.sqrt N := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, Real.sqrt_zero, inv_zero, add_zero]
  apply le_trans (sum_le_sum (s := range N) (fun n _ => sqrt_inv_step n))
  rw [sum_range_sub (fun j => 2 * Real.sqrt (j:ℕ))]
  simp

private def band (L j : ℕ) : ℝ :=
  (if j = 0 then 2 else 0) + 8 * (j:ℝ)⁻¹ +
    if j ∈ range (L+1) then 20 * (Real.sqrt j)⁻¹ else 0

private theorem band_nonneg (L j : ℕ) : 0 ≤ band L j := by
  unfold band
  split_ifs <;> positivity

private theorem band_sum (N L : ℕ) :
    (∑ j ∈ range (N+1), band L j) ≤ 2 + 8 * (1 + log N) + 40 * Real.sqrt L := by
  unfold band
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (by simp),
    ← mul_sum, sum_ite_mem _ _ (fun j : ℕ => 20 * (Real.sqrt j)⁻¹), ← mul_sum]
  apply add_le_add
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (inv_sum N) (by norm_num))
  · have hs := (sum_le_sum_of_subset_of_nonneg
      (inter_subset_right (s₁ := range (N+1)) (s₂ := range (L+1)))
      (f := fun j : ℕ => (Real.sqrt j)⁻¹) (fun j _ _ => by positivity)).trans (sqrt_inv_sum L)
    linarith

variable {ρ : ℂ} {η X : ℝ}

private theorem zeroIntegral_band (hρ : ρ.re = 1/2) (η : ℝ) (hX : 2 ≤ X)
    {j : ℕ} (hj : ⌊|ρ.im|⌋₊ = j) :
    ‖zeroIntegral η ρ X‖ ≤ band ⌊2 * |ω η| * X⌋₊ j * Real.sqrt X := by
  have hX' : 0 < X := by linarith
  unfold band
  by_cases hz : j = 0
  · simpa [hz] using zeroIntegral_trivial hρ η hX
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hj₀ : (0 : ℝ) < j := by linarith
  have hγ : (j:ℝ) ≤ |ρ.im| := hj ▸ Nat.floor_le (abs_nonneg _)
  rw [ite_eq_right hz, zero_add]
  split
  next h =>
    have hs := zeroIntegral_middle hρ η hX (hj'.trans hγ)
    apply hs.trans
    rw [add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    have ht := inv_anti₀ (by positivity : 0 < Real.sqrt j) (Real.sqrt_le_sqrt hγ)
    rw [div_eq_mul_inv, mul_right_comm]
    gcongr
  next h =>
    have hfar : 2 * |ω η| * X ≤ |ρ.im| := by
      by_contra! hh
      exact h (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hγ.trans hh.le))))
    apply (zeroIntegral_far hρ hX (hj₀.trans_le hγ) hfar).trans
    rw [add_zero, div_eq_mul_inv, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inv_anti₀ hj₀ hγ) (by norm_num)) (Real.sqrt_nonneg _)

private theorem band_cutoff (η : ℝ) {X : ℝ} (hX : 2 ≤ X) :
    Real.sqrt ⌊2 * |ω η| * X⌋₊ ≤ 4 * Real.sqrt X * Real.sqrt |η| := by
  have hx : 0 < X := by linarith
  have hw : |ω η| ≤ 8 * |η| := by
    rw [ω, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, (Nat.floor_le (by positivity)).trans ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt (abs_nonneg η)]
  linarith [mul_le_mul_of_nonneg_right hw hx.le]

theorem zero_sum_bands {k N : ℕ} {C : ℝ} (ρ : Fin k → ℂ)
    (hρ : ∀ i, (ρ i).re = 1/2 ∧ |(ρ i).im| ≤ (N:ℝ))
    (hcount : ∀ j : ℕ, ((univ.filter (fun i => ⌊|(ρ i).im|⌋₊ = j)).card : ℝ) ≤ C * log N)
    (hC : 0 < C) (η : ℝ) (hX : 2 ≤ X) (hN : 1 ≤ log N) :
    ‖∑ i, zeroIntegral η (ρ i) X‖ ≤
      C * log N * (2 + 8 * (1 + log N) + 40 * (4 * Real.sqrt X * Real.sqrt |η|)) *
        Real.sqrt X := by
  let L := ⌊2 * |ω η| * X⌋₊
  let J (i : Fin k) := ⌊|(ρ i).im|⌋₊
  have hJ : ∀ i ∈ univ, J i ∈ range (N+1) := by
    intro i _
    rw [mem_range]
    exact Nat.lt_succ_of_le (by simpa [J] using Nat.floor_le_floor (hρ i).2)
  have hl : 0 ≤ log N := by linarith
  apply (norm_sum_le _ _).trans
  rw [← sum_fiberwise_of_maps_to hJ]
  calc
    _ ≤ ∑ j ∈ range (N+1), C * log N * (band L j * Real.sqrt X) := by
      refine sum_le_sum fun j _ => ?_
      let S := univ.filter (fun i => J i = j)
      apply le_trans (b := ∑ _ ∈ S, band L j * Real.sqrt X)
      · exact sum_le_sum fun i hi => zeroIntegral_band (hρ i).1 η hX (mem_filter.mp hi).2
      · rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcount j)
          (mul_nonneg (band_nonneg _ _) (Real.sqrt_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum, ← sum_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (band_sum N L).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (band_cutoff η hX) (by norm_num)))

end Intersective.Shifted.BH
