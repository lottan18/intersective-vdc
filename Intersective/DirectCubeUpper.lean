import Intersective.DirectCubeArcs
import Intersective.Results

/-! # Section 3. A direct power saving for cubes -/
noncomputable section
open Finset Filter Real Polynomial
namespace Intersective.DirectCube

/-- Normalize the Section 3 witness by its mass at zero. -/
theorem normalized :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      delta (values (X^3)) N ≤ K * (quasiX (X^3) N)^(-(1/360:ℝ)) := by
  obtain ⟨c,A,hc,hA,h⟩ := arcs
  refine ⟨A/c,by positivity,?_⟩
  filter_upwards [h] with N hN
  let Y := quasiX (X^3) N
  let V := quasiV 3 Y
  let H := quasiH 3 Y (log N)
  let B := witness V Y H
  let E := Y^(-(1/360:ℝ))
  have hY : 0 ≤ Y := by unfold Y quasiX; simp only [leadingCoeff_X_pow]; positivity
  have he : 0 ≤ E := rpow_nonneg hY _
  obtain ⟨hH,hm,hb⟩ := hN
  obtain ⟨w,hw⟩ := support V H N
  apply normalized_delta _ _ w _ (mul_nonneg (div_nonneg hA.le hc.le) he)
  · rw [hw]
    exact (mul_pos hc hH).trans_le hm
  intro θ
  rw [hw,hw]
  change -(A/c * E) * (B 0).re ≤ (B θ).re
  calc
    _ ≤ -(A/c * E) * (c*H) := mul_le_mul_of_nonpos_left hm (by exact neg_nonpos.mpr (by positivity))
    _ = -(A*H*E) := by field_simp
    _ ≤ _ := hb θ

/-- With V = X^(1/30), X = (N/2)^(1/3), and σ = 1/6 the
direct argument gives, for instance, a saving of 1/1080. -/
theorem upper : PowerBound (X^3) (1/1080) := by
  obtain ⟨K,hK,hu⟩ := normalized
  refine ⟨K / (2:ℝ)^(-(1/1080:ℝ)), by positivity, ?_⟩
  filter_upwards [hu] with N hN
  refine hN.trans_eq ?_
  rw [quasiX,natDegree_X_pow,leadingCoeff_X_pow,Int.cast_one,mul_one,
    ← rpow_mul (by positivity),show 1/(↑(3:ℕ):ℝ)* -(1/360:ℝ) = -(1/1080:ℝ) by norm_num,
    div_rpow (by positivity) (by norm_num)]
  ring

theorem strong : StrongVdC (X^3) := ⟨1/1080,by norm_num,upper⟩

theorem differences : DiffBound (X^3) (1/1080) := upper.difference

end Intersective.DirectCube
