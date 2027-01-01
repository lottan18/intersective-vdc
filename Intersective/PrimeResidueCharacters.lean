import Intersective.PrimeResidueError

/-!
# Appendix B. The residue-class errors and their character sums

The principal character contributes the integral. The weighted identity
also applies to functions which do not vanish on the nonunits.
-/
noncomputable section
open Finset
open scoped Classical
namespace Intersective.Shifted
variable {M : ℕ} [NeZero M]

theorem weighted_residue_error (N : ℕ) (H η : ℝ) (F : ZMod M → ℂ) :
    (∑ u : ZMod M, residueError N H η u * F u) =
      (∑ n ∈ range (N+1), term H η n * F n) - integral H η * unitMean M F := by
  simp only [residueError,sub_mul,sum_sub_distrib]
  congr 1
  · simp only [sum_filter,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  · rw [unitMean_eq_sum,sum_units,sum_filter,mul_div_assoc',mul_sum]
    simp only [ite_mul,zero_mul,mul_ite,mul_zero,div_mul_eq_mul_div,sum_div,ite_div,zero_div]

theorem unitMean_character (χ : DirichletCharacter ℂ M) :
    unitMean M χ = if χ = 1 then 1 else 0 := by
  rw [unitMean_eq_sum,sum_units]
  by_cases hχ : χ = 1
  · have ht : (M.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne'
    rw [ite_eq_left hχ,← sum_units]
    simp [hχ,ZMod.card_units_eq_totient,ht]
  · rw [ite_eq_right hχ, sum_filter]
    have he (u : ZMod M) : (if IsUnit u then χ u else 0) = χ u := by
      split
      · rfl
      · rename_i hu
        exact (MulChar.map_nonunit χ hu).symm
    simp only [he,MulChar.sum_eq_zero_of_ne_one hχ,zero_div]

theorem character_residue_error (N : ℕ) (H η : ℝ) (χ : DirichletCharacter ℂ M) :
    (∑ u : ZMod M, residueError N H η u * χ u) =
      (∑ n ∈ range (N+1), term H η n * χ n) - (if χ = 1 then integral H η else 0) := by
  rw [weighted_residue_error,unitMean_character,mul_ite,mul_one,mul_zero]

end Intersective.Shifted
