import Intersective.PrimeExplicitCase
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Listing zeros with their multiplicities

The index set consists of pairs (z,i) with z in the given finite set
and 0 ≤ i < m(z). Reindexing by a finite ordinal preserves both the
weighted sums and the number in each unit band.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Intersective.Shifted

theorem index_zeros (Z : Finset ℂ) (m : ℂ → ℕ) {C : ℝ} {q N : ℕ}
    (hz : ∀ z ∈ Z, z.re = 1/2 ∧ |z.im| ≤ (N:ℝ))
    (hcount : ∀ j : ℕ, (∑ z ∈ Z with ⌊|z.im|⌋₊ = j, (m z:ℝ)) ≤
      C * log ((q:ℝ)*(j+4))) :
    ∃ (k : ℕ) (ρ : Fin k → ℂ), RawZeros C q N k ρ ∧
      ∀ F : ℂ → ℂ, ∑ i, F (ρ i) = ∑ z ∈ Z, (m z:ℂ) * F z := by
  let I := Σ z : ↥Z, Fin (m z)
  let k := Fintype.card I
  let E : Fin k ≃ I := (Fintype.equivFin I).symm
  let ρ (i : Fin k) := (E i).1.val
  have hs {R : Type} [Semiring R] (F : ℂ → R) :
      ∑ i, F (ρ i) = ∑ z ∈ Z, (m z:R) * F z := by
    change ∑ i, (fun a : I => F a.1.val) (E i) = _
    rw [Equiv.sum_comp E (fun a : I => F a.1.val), Fintype.sum_sigma]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact sum_coe_sort _ (fun z => (m z:R) * F z)
  refine ⟨k,ρ,⟨fun i => hz _ (E i).1.property,?_⟩,fun F => hs F⟩
  intro j
  refine le_trans ?_ (hcount j)
  rw [← sum_boole, sum_filter]
  apply le_of_eq
  simpa only [mul_ite, mul_one, mul_zero] using (hs (fun z => if ⌊|z.im|⌋₊ = j then (1:ℝ) else 0))

/-- A unit band of this list has O(log N) entries for q ≤ N. -/
theorem RawZeros.count {C : ℝ} {q N k : ℕ} {ρ : Fin k → ℂ}
    (hz : RawZeros C q N k ρ) (hC : 0 ≤ C) (hq : 1 ≤ q) (hqn : q ≤ N)
    (hN : 4 ≤ N) (j : ℕ) :
    ((univ.filter (fun i => ⌊|(ρ i).im|⌋₊ = j)).card : ℝ) ≤ 3*C*log N := by
  have hn : 4 ≤ (N:ℝ) := by exact_mod_cast hN
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  by_cases hj : j ≤ N
  · have hx : (q:ℝ) * (j+4) ≤ (N:ℝ)^3 := by
      have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
      rw [show (N:ℝ)^3 = N * (N:ℝ)^2 by ring]
      exact mul_le_mul (Nat.cast_le.mpr hqn) (by nlinarith) (by positivity) (by positivity)
    have hy := log_le_log (by positivity) hx
    rw [log_pow] at hy
    refine (hz.2 j).trans ((mul_le_mul_of_nonneg_left hy hC).trans_eq ?_)
    push_cast
    ring
  · have hzero : univ.filter (fun i => ⌊|(ρ i).im|⌋₊ = j) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      apply hj
      rw [← (mem_filter.mp hi).2]
      exact Nat.cast_le.mp ((Nat.floor_le (abs_nonneg _)).trans (hz.1 i).2)
    rw [hzero,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (log_nonneg (by linarith))

end Intersective.Shifted
