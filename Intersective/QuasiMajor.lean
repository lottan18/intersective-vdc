import Intersective.QuasiMajorTail
import Intersective.QuasiAbel

/-! # Appendix A. A major arc estimate for one progression

We partition the progression modulo vq. On each of the resulting progressions
the rational part of the phase is constant. Abel summation compares the smoothed
sum to its integral, with an error bounded in terms of the discrepancy
of the progression and the absolute derivative of the kernel. The resulting normalized complete sum multiplies
the same integral for every choice of r, v, a and q.
-/

noncomputable section
open Polynomial

namespace Intersective

open QuasiMajor

theorem quasi_major (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (n₀ : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {r v X : ℕ} {H : ℝ}, r < v → 0 < X → 0 < H → H ≤ X →
      ∀ (a : ℤ) (q : ℕ) [NeZero q] (η : ℝ),
      ‖quasiSum h r v n₀ X H (a / (q:ℝ) + η) - quasiT h r v a q / q * quasiIntegral h H η‖ ≤
        A * (q * (v:ℝ) * (1 + |η| * (X:ℝ)^h.natDegree) +
             H * Real.exp (-(((X:ℝ)/H)^h.natDegree)/2)) := by
  have hA := abelConstant_pos h n₀
  have hk' : 0 < h.natDegree := by omega
  have hB := mass_pos hk' (by norm_num : (0:ℝ) < 1/2)
  refine ⟨abelConstant h n₀ + mass h.natDegree (1/2), add_pos hA hB, ?_⟩
  intro r v X H hr hX hH _ a q _ η
  apply average_error h hr n₀ X H η a q
  intro i hi
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ t in (0:ℝ)..X, quasiKernel h H η t) _).trans ?_
  refine (add_le_add (sampled_finite_abel h hk hi n₀ hX hH η)
    (tail h hk' hH (Nat.cast_nonneg X) η)).trans ?_
  rw [Nat.cast_mul, mul_comm (v:ℝ), mul_add (abelConstant h n₀ + _)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (by positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity))

end Intersective
