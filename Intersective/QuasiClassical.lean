import Intersective.QuasiMinorDefs
import PaperLib.NumberTheory.ExponentialSum.WeylInequality

/-! # Appendix A. Classical Weyl implies the needed inequality in degrees two through five

The exponent 2^(1-k) is at least 1/(k(k-1)) for these degrees. If the
quantity raised to that power is larger than one, we use the trivial bound.
-/

noncomputable section
open Polynomial Finset

namespace Intersective

private theorem weyl_char (x : ℝ) : quasiPhase x = CircleMethod.stdExp x := by
  rw [quasiPhase, CircleMethod.stdExp]
  congr 1
  push_cast
  ring

private theorem weyl_range (P : ℝ[X]) (N : ℕ) :
    ∑ j ∈ range N, quasiPhase (P.eval (j:ℝ)) =
      ∑ j ∈ Ico (0:ℤ) N, CircleMethod.stdExp (P.eval (j:ℝ)) := by
  apply sum_bij (fun (j : ℕ) _ => (j:ℤ))
  · intro j hj
    exact mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast mem_range.mp hj⟩
  · intro i _ j _ hij
    exact Int.ofNat_injective hij
  · intro i hi
    obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
    exact ⟨i.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg hi1⟩
  · intro i _
    rw [weyl_char, Int.cast_natCast]

theorem bourgainWeyl_of_classical {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 5) :
    BourgainWeyl k := by
  intro ε he
  obtain ⟨C,hC,hW⟩ :=
    PaperLib.Polynomial.exists_pos_norm_sum_stdExp_le_of_rat_approx hk he
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro P hP p q hq hcop hap N hN
  have hQ : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt hq
  have hM : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hM' : (0:ℝ) < N := zero_lt_one.trans_le hM
  let U := 1/(q:ℝ) + 1/(N:ℝ) + (q:ℝ)/(N:ℝ)^k
  have hU : 0 < U := by unfold U; positivity
  have hK : 0 < (k:ℝ)*(k-1) := by interval_cases k <;> norm_num
  have hδ : 1/((k:ℝ)*(k-1)) ≤ 1 / (2:ℝ)^(k-1) := by interval_cases k <;> norm_num
  rcases le_total U 1 with hsmall | hlarge
  · rw [weyl_range]
    refine (hW P hP p q hq hcop hap N hN).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (Real.rpow_le_rpow_of_exponent_ge hU hsmall hδ)
      (Real.rpow_nonneg hU.le _) (by positivity)
  · have htriv : ‖∑ j ∈ range N, quasiPhase (P.eval (j:ℝ))‖ ≤ (N:ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp
    have hN' : (N:ℝ) ≤ (N:ℝ)^(1+ε) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM (show (1:ℝ) ≤ 1+ε by linarith)
    exact htriv.trans (hN'.trans ((le_mul_of_one_le_left (by positivity : 0 ≤ (N:ℝ)^(1+ε))
      (le_max_left 1 C)).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hlarge (by positivity)))))

theorem bourgainWeyl_two : BourgainWeyl 2 :=
  bourgainWeyl_of_classical le_rfl (by decide)

end Intersective
