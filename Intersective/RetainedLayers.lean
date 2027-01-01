import Intersective.Iteration
import Intersective.Symmetry
import Intersective.PrimeSelection
import Intersective.SquareLower

/-! # Retaining the frequencies divisible by a power of Q -/
noncomputable section
open Finset Polynomial Real
namespace Intersective

def retained (S : Finset ℕ) (Q d : ℕ) (a : ℕ → ℝ) (a₀ x : ℝ) :=
  cosineSum (S.filter (fun n => Q^d ∣ n)) id a a₀ x

theorem retained_eq_stage (S : Finset ℕ) (Q : ℕ) [NeZero Q] (d : ℕ)
    (a : ℕ → ℝ) (a₀ x : ℝ) :
    retained S Q d a a₀ x = stage S Q d a a₀ ((Q:ℝ)^d * x) := by
  unfold retained stage cosineSum
  apply congrArg (a₀ + ·)
  symm
  refine sum_bij (fun n _ => Q^d * n) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_filter.mpr ⟨mem_layer.mp hn,dvd_mul_right _ _⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos Q) _) hij
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    exact ⟨n/Q^d,mem_layer.mpr (by rwa [Nat.mul_div_cancel' hd]),Nat.mul_div_cancel' hd⟩
  · intro n _
    simp only [id_eq, Nat.cast_mul, Nat.cast_pow]
    ring_nf

theorem retained_zero (S : Finset ℕ) (Q : ℕ) [NeZero Q] (d : ℕ)
    (a : ℕ → ℝ) (a₀ : ℝ) :
    retained S Q d a a₀ 0 = stage S Q d a a₀ 0 := by
  rw [retained_eq_stage, mul_zero]

end Intersective
