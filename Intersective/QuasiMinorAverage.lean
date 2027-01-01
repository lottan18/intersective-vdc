import Intersective.QuasiMinor
import Intersective.QuasiUpperDefs

/-! # Appendix A. Averaging the minor arc estimate

In Section 6 each progression has common difference exactly v, so the
sum of |λᵥ| v^(1/(k−1)) is at most V². We use the bound V^(1+k/(k−1))
of the general argument and the same exponent 1/(8k²) at the end.
-/

noncomputable section
open Polynomial Finset Real

namespace Intersective

theorem quasi_minor_scale {k : ℕ} (hk : 2 ≤ k) {X H : ℝ} (hX : 1 ≤ X)
    (hH : X^(1 - 1/(48*(k:ℝ)^2)) ≤ H) :
    X^(1 + 1/(48*(k:ℝ)^2)) * (X^(2/3:ℝ))^(-(1/((k:ℝ)*(k-1)))) *
      (quasiV k X)^2 ≤ H * quasiErr k X := by
  have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by linarith
  have hk₁ : (0:ℝ) < k-1 := by linarith
  have hk₃ : (0:ℝ) < 2*k-1 := by linarith
  have hx₀ : 0 < X := by linarith
  have hV : (quasiV k X)^2 ≤ X^(1/(2*(k:ℝ)*(k-1))) := by
    calc
      _ ≤ (quasiV k X)^(1+(k:ℝ)/(k-1)) := by
        rw [← rpow_natCast]
        apply rpow_le_rpow_of_exponent_le (one_le_rpow hX (by positivity))
        have : 1 ≤ (k:ℝ)/(k-1) := (one_le_div hk₁).mpr (by linarith)
        push_cast
        linarith
      _ = _ := by
        rw [quasiV, ← rpow_mul hx₀.le]
        congr 1
        field_simp
        ring
  have he : 1 + 1/(48*(k:ℝ)^2) + 2/3 * -(1/((k:ℝ)*(k-1))) + 1/(2*(k:ℝ)*(k-1)) ≤
      1 - 1/(48*(k:ℝ)^2) + -(1/(8*(k:ℝ)^2)) := by
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left hV (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hH (by unfold quasiErr; positivity))
  rw [quasiErr, ← rpow_mul hx₀.le, ← rpow_add hx₀, ← rpow_add hx₀, ← rpow_add hx₀]
  exact rpow_le_rpow_of_exponent_le hX he

private theorem weight_cost {k : ℕ} (hk : 2 ≤ k) {V σ : ℝ} (hV : 0 ≤ V) (hσ : 0 ≤ σ)
    {v : ℕ} (hv : 1 ≤ v) :
    |quasiWeight ⌊V⌋₊ σ v| * (v:ℝ)^(1/((k:ℝ)-1)) ≤ V := by
  have hv₁ : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hv₀ : (0:ℝ) < v := zero_lt_one.trans_le hv₁
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hc : 1/((k:ℝ)-1) ≤ 1 := (div_le_one (by linarith : 0 < (k:ℝ)-1)).mpr (by linarith)
  refine (mul_le_mul (quasiWeight_bound hv hσ)
    (rpow_le_self_of_one_le hv₁ hc) (by positivity) (by positivity)).trans ?_
  rw [div_mul_cancel₀ _ hv₀.ne']
  exact Nat.floor_le hV

theorem quasi_minor_average (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff)
    (hi : Counting.IsIntersective h) (hb : BourgainWeyl h.natDegree) :
    ∃ B : ℝ, 0 < B ∧ ∀ {X H θ σ : ℝ} {n₀ : ℕ}, 2 ≤ X → 0 < H →
      X ^ (1 - 1/(48*(h.natDegree:ℝ)^2)) ≤ H → 0 ≤ σ → ¬quasiMajorArc h X θ →
      ‖quasiB h hi n₀ (quasiV h.natDegree X) σ X H θ‖ ≤ B * H * quasiErr h.natDegree X := by
  have hk₂ : (2:ℝ) ≤ h.natDegree := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < h.natDegree := by linarith
  let ε := 1/(48*(h.natDegree:ℝ)^2)
  obtain ⟨B,hB,hminor⟩ := quasi_minor h hk ha hb (show 0 < ε by unfold ε; positivity)
  refine ⟨B,hB,?_⟩
  intro X H θ σ n₀ hX hH hH' hσ hm
  let V := quasiV h.natDegree X
  let L := X^(1+ε) * (X^(2/3:ℝ))^(-(1/((h.natDegree:ℝ)*(h.natDegree-1))))
  have hx₁ : 1 ≤ X := by linarith
  have hx₀ : 0 < X := by linarith
  have hv : 0 < V := by unfold V quasiV; positivity
  have hL : 0 < L := by unfold L; positivity
  have hVX : V ≤ X := by
    have hd : 1 ≤ 2*(h.natDegree:ℝ)*(2*h.natDegree-1) := by nlinarith
    exact rpow_le_self_of_one_le hx₁ ((div_le_one (by linarith)).mpr hd)
  unfold quasiB
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ Icc 1 ⌊V⌋₊, B * L * V := by
      apply sum_le_sum
      intro v hv'
      obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv'
      have hvX : (v:ℝ) ≤ X :=
        (Nat.cast_le.mpr hv₂).trans ((Nat.floor_le hv.le).trans hVX)
      have hbnd := hminor (n₀ := n₀) hX hH (quasiResidue_lt h hi hv₁) hvX hm
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left hbnd (abs_nonneg _)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (weight_cost hk hv.le hσ hv₁) (by positivity : 0 ≤ B*L))
      unfold L
      exact le_of_eq (by ring)
    _ ≤ V * (B * L * V) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hv.le) (by positivity)
    _ = B * (L * V^2) := by ring
    _ ≤ _ := by
      rw [mul_assoc B H]
      exact mul_le_mul_of_nonneg_left (quasi_minor_scale hk hx₁ hH') hB.le

end Intersective
