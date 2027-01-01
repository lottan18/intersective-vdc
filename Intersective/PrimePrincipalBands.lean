import Intersective.PrimeExplicitIndex
import Mathlib.Tactic

/-! # Counting zeta zeros in half-open unit bands

The explicit formula counts zeros in closed boxes. To handle zeros
exactly on a boundary, cover the band [j,j+1) by the two successive
differences (j−1,j] and (j,j+1]. The initial band lies in the first box.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Intersective.Shifted

theorem principal_bands (Z : ℝ → Finset ℂ) (m : ℂ → ℕ) (P : ℂ → Prop)
    (hz : ∀ T z, z ∈ Z T ↔ P z ∧ |z.im| ≤ T)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
      (((∑ z ∈ Z (T+1), m z) - ∑ z ∈ Z T, m z : ℕ) : ℝ) ≤ C * log (T+2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N j : ℕ),
      (∑ z ∈ Z N with ⌊|z.im|⌋₊ = j, (m z:ℝ)) ≤ C * log ((j:ℝ)+4) := by
  obtain ⟨C,hC,hstrip⟩ := hc
  let B (T : ℝ) := ∑ z ∈ Z T, m z
  have hl4 : 0 < log 4 := log_pos (by norm_num)
  have hB (T : ℝ) : 0 ≤ (B T:ℝ) := Nat.cast_nonneg _
  have hB₀ := hB 1
  refine ⟨(B 1:ℝ)/log 4 + 2*C, by positivity, ?_⟩
  intro N j
  let U := (Z N).filter fun z => ⌊|z.im|⌋₊ = j
  have hUm (z : ℂ) (hu : z ∈ U) : P z ∧ (j:ℝ) ≤ |z.im| ∧ |z.im| < (j:ℝ)+1 := by
    obtain ⟨hzN,hf⟩ := mem_filter.mp hu
    rw [← hf]
    exact ⟨((hz _ _).mp hzN).1, Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hlog : 0 ≤ log ((j:ℝ)+4) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [add_mul, ← Nat.cast_sum]
  by_cases hj : j = 0
  · have hsub : U ⊆ Z 1 := by
      intro z hu
      obtain ⟨hp,_,ht⟩ := hUm z hu
      exact (hz _ _).mpr ⟨hp,by simpa [hj] using ht.le⟩
    have hlt : (↑(∑ z ∈ U, m z) : ℝ) ≤ (B 1:ℝ) :=
      Nat.cast_le.mpr (sum_le_sum_of_subset hsub)
    refine hlt.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [hj, Nat.cast_zero, zero_add, div_mul_cancel₀ _ hl4.ne']
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hsub : U ⊆ Z ((j:ℝ)+1) \ Z ((j:ℝ)-1) := by
    intro z hu
    obtain ⟨hp,hlo,hhi⟩ := hUm z hu
    exact mem_sdiff.mpr ⟨(hz _ _).mpr ⟨hp,hhi.le⟩,fun he => by
      have := ((hz _ _).mp he).2
      linarith⟩
  have hnest : Z ((j:ℝ)-1) ⊆ Z ((j:ℝ)+1) := by
    intro z hu
    obtain ⟨hp,ht⟩ := (hz _ _).mp hu
    exact (hz _ _).mpr ⟨hp, by linarith⟩
  have hcount : (∑ z ∈ U, m z) ≤ B ((j:ℝ)+1) - B (j:ℝ) + (B (j:ℝ) - B ((j:ℝ)-1)) := by
    have hle := sum_le_sum_of_subset (f := m) hsub
    have hdiff := sum_sdiff (f := m) hnest
    unfold B
    omega
  have h₁ := hstrip j (Nat.cast_nonneg j)
  have h₂ := hstrip ((j:ℝ)-1) (by linarith)
  rw [sub_add_cancel] at h₂
  refine (Nat.cast_le.mpr hcount).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [Nat.cast_add, two_mul, add_mul]
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (by linarith)) hC.le)) (h₂.trans (mul_le_mul_of_nonneg_left
      (log_le_log (by linarith) (by linarith)) hC.le))

end Intersective.Shifted
