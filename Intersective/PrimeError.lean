import Intersective.PrimeClassError
import Intersective.PrimeParseval

/-! # Appendix B. The estimate (9)

Choose M = dr, where a/q is the reduced expression for b/(dr).
The residue class estimate `residue_error_sq` bounds the first factor
in Cauchy–Schwarz. The second moment of g_d contributes at most r·6^ω(d).
-/
noncomputable section
open Filter Finset Real
namespace Intersective.Shifted

theorem reduction (hc : SmoothedCharacter) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (a : ℤ) (q d r : ℕ) (η : ℝ),
      0 < q → Squarefree d → 0 < r → d.lcm q ∣ d*r →
      (d:ℝ) * r ≤ (N:ℝ)^(2/3:ℝ) → |η| ≤ (N:ℝ)^(-(1/2:ℝ)) →
      ‖part N (height N) (a/(q:ℝ)+η) d - principal a q d * integral (height N) η‖ ≤
        (height N)^(1/2+ε) * √((r:ℝ) * (1 + height N * |η|)) := by
  filter_upwards [residue_error_sq hc he,small_powers he,height_tendsto.eventually_gt_atTop 0,
    eventually_ge_atTop 1] with N hclass hsmall hH hN a q d r η hq hd hr hm hM hη
  let : NeZero d := ⟨hd.ne_zero⟩
  let : NeZero r := ⟨hr.ne'⟩
  have hMN : (d:ℝ) * r ≤ N := hM.trans
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hN) (by norm_num))
  have hdN := (le_mul_of_one_le_right (Nat.cast_nonneg d)
    (by exact_mod_cast hr : (1:ℝ) ≤ r)).trans hMN
  exact class_error_sq N hH hd hq hm (hsmall d (Nat.pos_of_ne_zero hd.ne_zero) hdN).1
    (hclass (d*r) (by simpa using hM) η hη)

end Intersective.Shifted
