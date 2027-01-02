import Intersective.DilationSector

/-! # Section 3. The Poisson error and the Gaussian tail -/
noncomputable section
open Real Filter Squares Squares.Gaussian Squares.UpperConstruction
namespace Intersective.SquareDilation

def cost := poissonConstant + (2 + √(2*π))

theorem cost_pos : 0 < cost := by unfold cost poissonConstant; positivity

namespace Cut
variable {N : ℕ} (D : Cut N)
include D

theorem tail_cost : cutoffError (H N) N ≤ 2 + √(2*π) := by
  have hp := D.pos
  have hn := zero_lt_one.trans_le D.hN
  unfold cutoffError
  calc
    _ ≤ 1 + (N:ℝ)⁻¹ * (1 + √(2*π) * N) := by
      gcongr
      · exact D.tail
      · exact D.hHi
    _ ≤ _ := by
      rw [mul_add, ← mul_assoc, mul_comm ((N:ℝ)⁻¹) (√(2*π)), mul_assoc, inv_mul_cancel₀ hn.ne']
      linarith [inv_le_one_of_one_le₀ D.hN]

theorem scale : √(H N) * (⌊V N⌋₊ : ℝ)^2 ≤ H N ^ (3/4:ℝ) := by
  have h := D.pos
  calc
    _ ≤ √(H N) * (V N)^2 := by gcongr; exact Nat.floor_le D.vpos.le
    _ = _ := by
      rw [V, sqrt_eq_rpow, ← rpow_mul_natCast h.le, ← rpow_add h]
      norm_num

/-- The uniform Poisson estimate, before cutting the frequencies to [1,N]. -/
theorem poisson {q a : ℕ} [NeZero q] {θ η σ : ℝ}
    (hs : 0 ≤ σ) (ha : a.Coprime q) (hphase : PhaseIdentity θ q a η)
    (hq : (q:ℝ) ≤ H N) (hη : |η| ≤ 2/((q:ℝ)*H N)) :
    ‖fullSum ⌊V N⌋₊ (b σ) (H N) θ -
      completeAverage q a ⌊V N⌋₊ (b σ) * oscillatoryIntegral (H N) η‖ ≤
      poissonConstant * H N ^ (3/4:ℝ) := by
  apply (fullSum_approximation ha _ _ (b_bound hs) D.pos hphase hq hη).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left D.scale (by unfold poissonConstant; positivity)

theorem cost_le : analyticError ⌊V N⌋₊ (H N) N ≤ cost * H N ^ (3/4:ℝ) := by
  have h1 := Real.one_le_sqrt.mpr (le_trans (by norm_num) D.hH)
  have ht := D.tail_cost.trans (le_mul_of_one_le_right (by positivity) h1)
  calc
    _ ≤ (poissonConstant * √(H N) + (2 + √(2*π)) * √(H N)) * (⌊V N⌋₊:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl ht) (sq_nonneg _)
    _ ≤ _ := by
      rw [← add_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left D.scale cost_pos.le

theorem cost_ratio {c : ℝ} (hc : c ≤ 1) :
    analyticError ⌊V N⌋₊ (H N) N / H N ≤ cost * saving c N := by
  apply (div_le_div_of_nonneg_right D.cost_le D.pos.le).trans
  rw [mul_div_assoc, show (3/4:ℝ) = -(1/4)+1 by norm_num, rpow_add D.pos,
    rpow_one, mul_div_cancel_right₀ _ D.pos.ne']
  exact mul_le_mul_of_nonneg_left (D.negative_quarter hc) cost_pos.le

end Cut
end Intersective.SquareDilation
