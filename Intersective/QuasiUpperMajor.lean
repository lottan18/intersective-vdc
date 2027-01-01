import Intersective.QuasiUpperScale
import Intersective.QuasiMajor
import Intersective.QuasiMajorIntegral

/-! # Averaging the major arc estimates of Appendix A -/
noncomputable section
open Finset Polynomial Real
namespace Intersective

theorem quasiC_zero (h : ℤ[X]) (hi : Counting.IsIntersective h)
    {V : ℕ} (hV : 0 < V) (σ : ℝ) :
    quasiC h hi V σ 0 1 = 1 := by
  simp [quasiC, quasiT, ← Complex.ofReal_sum, quasiWeight_one hV]

private theorem weighted_bound {V σ B : ℝ} (hV : 1 ≤ V) (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    {k : ℕ} (hk : 2 ≤ k) (F : ℕ → ℂ) (hF : ∀ v ∈ Icc 1 ⌊V⌋₊, ‖F v‖ ≤ B * v) :
    ‖∑ v ∈ Icc 1 ⌊V⌋₊, (quasiWeight ⌊V⌋₊ σ v : ℂ) * F v‖ ≤ B * V^(k+1) := by
  have hv0 : 0 ≤ V := by linarith
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ Icc 1 ⌊V⌋₊, B * V := by
      refine sum_le_sum fun v hv => ?_
      have hv1 : 0 < v := (mem_Icc.mp hv).1
      have hv' : 0 < (v:ℝ) := Nat.cast_pos.mpr hv1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul (quasiWeight_bound hv1 hσ) (hF v hv)
        (norm_nonneg _) (by positivity)).trans ?_
      rw [show (⌊V⌋₊:ℝ)/v * (B * v) = B * ⌊V⌋₊ by field_simp]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hv0) hB
    _ = (⌊V⌋₊:ℝ) * (B * V) := by simp [Nat.card_Icc]
    _ ≤ V * (B * V) := mul_le_mul_of_nonneg_right (Nat.floor_le hv0) (by positivity)
    _ = B * V^2 := by ring
    _ ≤ B * V^(k+1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV (by omega)) hB

private theorem local_cost {h : ℤ[X]} {N : ℕ} {b : ℝ} (D : QuasiCut h N b)
    {v q : ℕ} (hv : 0 < v) {η : ℝ}
    (hq : (q:ℝ) ≤ (h.leadingCoeff:ℝ) * quasiX h N^(2/3:ℝ))
    (hη : (q:ℝ) * |η| * (quasiX h N)^h.natDegree ≤ quasiX h N^(2/3:ℝ)) :
    let X := quasiX h N
    let H := quasiH h.natDegree X (log N)
    q * (v:ℝ) * (1 + |η| * (⌊X⌋₊:ℝ)^h.natDegree) +
      H * exp (-(((⌊X⌋₊:ℝ)/H)^h.natDegree)/2) ≤
      ((h.leadingCoeff:ℝ)+2) * X^(2/3:ℝ) * v := by
  intro X H
  let Y := X^(2/3:ℝ)
  have hY : 1 ≤ Y := one_le_rpow D.Xone (by norm_num)
  have hv' : 1 ≤ (v:ℝ) := by exact_mod_cast hv
  have hYv : 1 ≤ Y * (v:ℝ) := one_le_mul_of_one_le_of_one_le hY hv'
  have hη' : (q:ℝ) * |η| * (⌊X⌋₊:ℝ)^h.natDegree ≤ Y :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.floor_le D.Xpos.le)
      h.natDegree) (by positivity)).trans hη
  have hm : (q:ℝ) * (v:ℝ) * (1 + |η| * (⌊X⌋₊:ℝ)^h.natDegree) ≤
      ((h.leadingCoeff:ℝ)+1) * Y * v := by
    linarith only [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg v),
      mul_le_mul_of_nonneg_right hη' (Nat.cast_nonneg v)]
  exact (add_le_add hm (D.tail.trans hYv)).trans_eq (by unfold Y; ring)

/-- The main term is the normalized complete sum times the common integral. -/
theorem quasi_major_average (h : ℤ[X]) (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) (hi : Counting.IsIntersective h) (n₀ : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {N : ℕ} {b σ : ℝ}, QuasiCut h N b → 0 ≤ σ →
      ∀ (a : ℤ) (q : ℕ) [NeZero q] (η : ℝ),
      (q:ℝ) ≤ (h.leadingCoeff:ℝ) * quasiX h N^(2/3:ℝ) →
      (q:ℝ) * |η| * (quasiX h N)^h.natDegree ≤ quasiX h N^(2/3:ℝ) →
      let X := quasiX h N
      let H := quasiH h.natDegree X (log N)
      let V := quasiV h.natDegree X
      ‖quasiB h hi n₀ V σ X H (a / (q:ℝ) + η) -
        quasiC h hi ⌊V⌋₊ σ a q * quasiIntegral h H η‖ ≤ A * H * quasiErr h.natDegree X := by
  obtain ⟨A,hA,hest⟩ := quasi_major h hk n₀
  have ha' : 0 < (h.leadingCoeff:ℝ) := by exact_mod_cast ha
  refine ⟨A * ((h.leadingCoeff:ℝ)+2),by positivity,?_⟩
  intro N b σ D hσ a q _ η hq hη X H V
  have hV : 1 ≤ V := D.Vone
  have hX := D.Xpos
  let F (v : ℕ) := quasiSum h (quasiResidue h hi v) v n₀ ⌊X⌋₊ H (a / (q:ℝ) + η) -
    quasiT h (quasiResidue h hi v) v a q / q * quasiIntegral h H η
  let B := A * ((h.leadingCoeff:ℝ)+2) * X^(2/3:ℝ)
  have hB : 0 ≤ B := by unfold B X; positivity
  have hF (v : ℕ) (hv : v ∈ Icc 1 ⌊V⌋₊) : ‖F v‖ ≤ B * v := by
    have hv0 : 0 < v := (mem_Icc.mp hv).1
    have hr := quasiResidue_lt h hi hv0
    refine (hest hr (Nat.floor_pos.mpr D.Xone) D.Hpos D.hHhi a q η).trans ?_
    refine (mul_le_mul_of_nonneg_left (local_cost D hv0 hq hη) hA.le).trans_eq ?_
    unfold B X
    ring
  rw [quasiB, quasiC, sum_div, sum_mul, ← sum_sub_distrib]
  refine le_trans ?_ ((weighted_bound hV hσ hB hk F hF).trans ?_)
  · apply le_of_eq
    congr 1
    refine sum_congr rfl fun v _ => ?_
    unfold F
    ring
  · unfold B
    rw [mul_assoc (_ * _), mul_assoc (_ * _) H]
    exact mul_le_mul_of_nonneg_left (quasi_major_scale hk D.Xone D.hHlo) (by positivity)

end Intersective
