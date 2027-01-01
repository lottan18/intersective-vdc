import Intersective.QuasiMinorApprox
import Intersective.QuasiMinorProgression
import Intersective.QuasiMinorScale
import Intersective.QuasiMinorPartial

/-! # Appendix A. The minor arc estimate on a single progression

Apply Dirichlet's theorem to the leading coefficient after the change
of variables on the progression. The minor arc hypothesis excludes
small denominators. The polynomial Weyl bound then applies uniformly
to all partial sums, and Abel summation inserts the smooth weight.
-/

noncomputable section
open Polynomial Finset

namespace Intersective

open QuasiMinor

theorem quasi_minor (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff)
    (hb : BourgainWeyl h.natDegree) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {X H θ : ℝ} {r v n₀ : ℕ}, 2 ≤ X → 0 < H → r < v →
      (v:ℝ) ≤ X → ¬quasiMajorArc h X θ →
      ‖quasiSum h r v n₀ ⌊X⌋₊ H θ‖ ≤ B * X^(1+ε) *
        (X^(2/3:ℝ))^(-(1/((h.natDegree:ℝ)*(h.natDegree-1)))) *
        (v:ℝ)^(1/((h.natDegree:ℝ)-1)) := by
  obtain ⟨C,hC,hW⟩ := hb ε he
  let δ := 1/((h.natDegree:ℝ)*(h.natDegree-1))
  refine ⟨2 * C * (2:ℝ)^ε * (3:ℝ)^δ, by positivity, ?_⟩
  intro X H θ r v n₀ hX hH hr hv hm
  have hv' : 0 < v := by omega
  have hv₁ : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hX' : 0 < X := by linarith
  have hY := Real.rpow_le_self_of_one_le (by linarith : 1 ≤ X) (by norm_num : (2/3:ℝ) ≤ 1)
  obtain ⟨a,R,hR,hcop,hRX,hYR,hap⟩ := minor_approx h hk ha hX hv' hm
  apply partial_quasiSum h r v n₀ θ hX'.le hH (by positivity)
  intro t ht
  by_cases hs : ((Icc n₀ t).filter fun n => n % v = r).Nonempty
  · obtain ⟨b,M,hM,hMt,hsum⟩ := translate hv' hs
    have hMX : (M:ℝ) * (v:ℝ) ≤ 2 * X := by
      have h₁ : M*v ≤ t+v := by
        refine (Nat.mul_le_mul_right v hMt).trans ?_
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self t v) v
      have h₂ : (M:ℝ) * v ≤ (t:ℝ)+v := by exact_mod_cast h₁
      have h₃ : (t:ℝ) ≤ X := (Nat.cast_le.mpr ht).trans (Nat.floor_le hX'.le)
      linarith
    have hAP : |(progressionPoly h b v θ).coeff h.natDegree - a/(R:ℝ)| ≤ 1/(R:ℝ)^2 := by
      rw [progression_coeff h b hv' θ]
      exact hap
    have hweyl := hW _ (progression_degree h b hv' θ) a R hR hcop hAP M hM
    simp only [progression_eval] at hweyl
    rw [hsum, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hweyl (Nat.cast_nonneg v)).trans
      (scale hk hX' (by positivity) hY hv₁ (Nat.cast_pos.mpr hM)
        hMX (Nat.cast_pos.mpr hR) hRX hYR hC he)
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty, mul_zero, norm_zero]
    positivity

end Intersective
