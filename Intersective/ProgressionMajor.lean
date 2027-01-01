import Intersective.ProgressionAverage
import Intersective.QuasiUpperScale
import Intersective.QuasiMajor
import Intersective.QuasiMajorIntegral

/-! # Appendix A. The major arc estimate for arbitrary progression families

Averaging does not enlarge a bound uniform over the progression choices
at fixed v. The loss from the outer weights is V^(k+1).
-/
noncomputable section
open Finset Polynomial Real
open Intersective.Paired (avg)
namespace Intersective.SectionFive

theorem globalC_zero (h : ℤ[X]) (F : Family) {V : ℝ} {w : ℕ → ℝ} (hw : Weights V w) :
    globalC h F ⌊V⌋₊ w 0 1 = 1 := by
  simp [globalC,T_zero,← Complex.ofReal_sum,hw.one]

/-- The two applications take β=k and β=k/(k−1), respectively. -/
theorem weighted_bound {V B β : ℝ} {w : ℕ → ℝ} (hV : 1 ≤ V) (hw : Weights V w) (hB : 0 ≤ B)
    (hβ : 1 ≤ β) (f : ℕ → ℂ) (hf : ∀ v ∈ Icc 1 ⌊V⌋₊, ‖f v‖ ≤ B * (v:ℝ)^β) :
    ‖∑ v ∈ Icc 1 ⌊V⌋₊, (w v : ℂ) * f v‖ ≤ B * V^(β+1) := by
  have hv0 : 0 < V := lt_of_lt_of_le zero_lt_one hV
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ Icc 1 ⌊V⌋₊, B * V^β := by
      refine sum_le_sum fun v hv => ?_
      have hv1 : 0 < v := (mem_Icc.mp hv).1
      have hv' : 0 < (v:ℝ) := Nat.cast_pos.mpr hv1
      have hvV : (v:ℝ) ≤ V := (Nat.cast_le.mpr (mem_Icc.mp hv).2).trans (Nat.floor_le hv0.le)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul (hw.bound v hv) (hf v hv)
        (norm_nonneg _) (by positivity)).trans ?_
      calc
        _ = B * (V * (v:ℝ)^(β-1)) := by rw [rpow_sub_one hv'.ne']; ring
        _ ≤ B * (V * V^(β-1)) := mul_le_mul_of_nonneg_left (mul_le_mul
          le_rfl (rpow_le_rpow hv'.le hvV (sub_nonneg.mpr hβ))
          (by positivity) hv0.le) hB
        _ = _ := by rw [rpow_sub_one hv0.ne',mul_div_cancel₀ _ hv0.ne']
    _ = (⌊V⌋₊:ℝ) * (B * V^β) := by simp [Nat.card_Icc]
    _ ≤ V * (B * V^β) := mul_le_mul_of_nonneg_right (Nat.floor_le hv0.le) (by positivity)
    _ = _ := by rw [rpow_add_one hv0.ne']; ring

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

/-- Lemma 5.1 with the common main term C(a,q) I(η) / q. -/
theorem major_average {h : ℤ[X]} {M : ℕ} (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) (hM : 0 < M) (n₀ : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {N : ℕ} {b : ℝ} {F : Family} {w : ℕ → ℝ},
      QuasiCut h N b → Bounded h.natDegree M (quasiV h.natDegree (quasiX h N)) F →
      Weights (quasiV h.natDegree (quasiX h N)) w →
      ∀ (a : ℤ) (q : ℕ) [NeZero q] (η : ℝ),
      (q:ℝ) ≤ (h.leadingCoeff:ℝ) * quasiX h N^(2/3:ℝ) →
      (q:ℝ) * |η| * (quasiX h N)^h.natDegree ≤ quasiX h N^(2/3:ℝ) →
      let X := quasiX h N
      let H := quasiH h.natDegree X (log N)
      let V := quasiV h.natDegree X
      ‖BH h F n₀ V w X H (a / (q:ℝ) + η) -
        globalC h F ⌊V⌋₊ w a q / q * quasiIntegral h H η‖ ≤ A * H * quasiErr h.natDegree X := by
  obtain ⟨A,hA,hest⟩ := quasi_major h hk n₀
  have ha' : 0 < (h.leadingCoeff:ℝ) := by exact_mod_cast ha
  let K := A * ((h.leadingCoeff:ℝ)+2) * M
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro N b F w D hstep hw a q _ η hq hη X H V
  have hX : 0 < X := D.Xpos
  let f (v : ℕ) := avg (fun i : (F v).ι =>
    quasiSum h ((F v).r i) ((F v).ℓ i) n₀ ⌊X⌋₊ H (a/(q:ℝ)+η) -
    quasiT h ((F v).r i) ((F v).ℓ i) a q / q * quasiIntegral h H η)
  let B := K * X^(2/3:ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hf (v : ℕ) (hv : v ∈ Icc 1 ⌊V⌋₊) : ‖f v‖ ≤ B * (v:ℝ)^(h.natDegree:ℝ) := by
    refine norm_avg_le fun i => ?_
    refine (hest ((F v).lt i) (Nat.floor_pos.mpr D.Xone) D.Hpos D.hHhi a q η).trans ?_
    refine (mul_le_mul_of_nonneg_left (local_cost D (lt_of_le_of_lt (Nat.zero_le _) ((F v).lt i)) hq hη) hA.le).trans ?_
    have hi : ((F v).ℓ i:ℝ) ≤ M * (v:ℝ)^h.natDegree := by
      exact_mod_cast hstep v hv i
    rw [rpow_natCast]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi
      (by have := D.Xpos; positivity : 0 ≤ ((h.leadingCoeff:ℝ)+2)*X^(2/3:ℝ))) hA.le).trans_eq ?_
    unfold B K
    ring
  have hk' : 1 ≤ (h.natDegree:ℝ) := by exact_mod_cast (show 1 ≤ h.natDegree by omega)
  rw [BH,globalC,sum_div,sum_mul,← sum_sub_distrib]
  refine le_trans ?_ ((weighted_bound D.Vone hw hB hk' f hf).trans ?_)
  · apply le_of_eq
    congr 1
    refine sum_congr rfl fun v _ => ?_
    unfold f
    rw [T_eq, ← avg_sub_div_mul]
    ring
  · have he : (h.natDegree:ℝ)+1 = ((h.natDegree+1:ℕ):ℝ) := by simp
    unfold B
    rw [he,rpow_natCast,mul_assoc K,mul_assoc K H]
    exact mul_le_mul_of_nonneg_left (quasi_major_scale hk D.Xone D.hHlo) hK.le

end Intersective.SectionFive
