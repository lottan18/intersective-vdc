import Intersective.ProgressionMajor
import Intersective.QuasiMinor

/-! # Appendix A. The minor arc estimate for arbitrary progression families

On a progression of step ℓ the loss is ℓ^(1/(k−1)). Since ℓ ≤ M v^k,
summing the weighted averages costs at most a constant times
V^(1+k/(k−1)). This is precisely X^(1/(2k(k−1))) at the paper's cutoff.
-/
noncomputable section
open Filter Polynomial Finset Real
namespace Intersective.SectionFour

private theorem minor_scale {k : ℕ} (hk : 2 ≤ k) {X H : ℝ} (hX : 1 ≤ X)
    (hH : X^(1 - 1/(48*(k:ℝ)^2)) ≤ H) :
    X^(1 + 1/(48*(k:ℝ)^2)) * (X^(2/3:ℝ))^(-(1/((k:ℝ)*(k-1)))) *
      (quasiV k X)^((k:ℝ)/(k-1)+1) ≤ H * quasiErr k X := by
  have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by linarith
  have hk₁ : (0:ℝ) < k-1 := by linarith
  have hk₃ : (0:ℝ) < 2*k-1 := by linarith
  have hx₀ : 0 < X := by linarith
  have hV : (quasiV k X)^((k:ℝ)/(k-1)+1) = X^(1/(2*(k:ℝ)*(k-1))) := by
    rw [quasiV, ← rpow_mul hx₀.le]
    congr 1
    field_simp
    ring
  have he : 1 + 1/(48*(k:ℝ)^2) + 2/3 * -(1/((k:ℝ)*(k-1))) + 1/(2*(k:ℝ)*(k-1)) ≤
      1 - 1/(48*(k:ℝ)^2) + -(1/(8*(k:ℝ)^2)) := by
    field_simp
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hH (by unfold quasiErr; positivity))
  rw [hV, quasiErr, ← rpow_mul hx₀.le, ← rpow_add hx₀, ← rpow_add hx₀, ← rpow_add hx₀]
  exact rpow_le_rpow_of_exponent_le hX he

/-- The estimate for a single progression assumes ℓ ≤ X. This holds
uniformly over all choices for sufficiently large N. -/
private theorem small_step {k : ℕ} (hk : 2 ≤ k) {M X : ℝ} (hM : 0 < M)
    (hX : 1 ≤ X) (hMX : M^2 ≤ X) :
    M * (quasiV k X)^k ≤ X := by
  have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by linarith
  have hk₁ : (0:ℝ) < 2*k-1 := by linarith
  have hx : 0 ≤ X := by linarith
  have hm : M ≤ Real.sqrt X := (Real.le_sqrt hM.le hx).mpr hMX
  have hv : (quasiV k X)^k ≤ Real.sqrt X := by
    rw [quasiV,← rpow_mul_natCast hx,Real.sqrt_eq_rpow]
    apply rpow_le_rpow_of_exponent_le hX
    field_simp
    nlinarith
  exact (mul_le_mul hm hv (by unfold quasiV; positivity) (by positivity)).trans_eq
    (Real.mul_self_sqrt hx)

/-- Lemma 4.2 for the full sum in (4.2). -/
theorem minor_average {h : ℤ[X]} {M : ℕ} (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) (hb : BourgainWeyl h.natDegree) (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ {b θ : ℝ} {n₀ : ℕ} {F : Family} {w : ℕ → ℝ},
      QuasiCut h N b → Bounded h.natDegree M (quasiV h.natDegree (quasiX h N)) F →
      Weights (quasiV h.natDegree (quasiX h N)) w → ¬quasiMajorArc h (quasiX h N) θ →
      let X := quasiX h N
      let H := quasiH h.natDegree X (log N)
      let V := quasiV h.natDegree X
      ‖BH h F n₀ V w X H θ‖ ≤ B * H * quasiErr h.natDegree X := by
  have hk₂ : (2:ℝ) ≤ h.natDegree := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < h.natDegree := by linarith
  have hk₁ : (0:ℝ) < (h.natDegree:ℝ)-1 := by linarith
  let ε := 1/(48*(h.natDegree:ℝ)^2)
  let α := 1/((h.natDegree:ℝ)-1)
  let β := (h.natDegree:ℝ)/(h.natDegree-1)
  have hα : 0 ≤ α := by unfold α; positivity
  have hβ : 1 ≤ β := (one_le_div hk₁).mpr (by linarith)
  obtain ⟨B,hB,hminor⟩ := quasi_minor h hk ha hb (show 0 < ε by unfold ε; positivity)
  let K := B * (M:ℝ)^α
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [(quasiX_tendsto h hk ha).eventually (eventually_ge_atTop ((M:ℝ)^2))]
    with N hMX
  intro b θ n₀ F w D hstep hw hm X H V
  let L := X^(1+ε) * (X^(2/3:ℝ))^(-(1/((h.natDegree:ℝ)*(h.natDegree-1))))
  have hx₀ : 0 < X := D.Xpos
  have hV : 0 < V := D.Vpos
  have hL : 0 < L := by unfold L; positivity
  have hsmall : (M:ℝ)*V^h.natDegree ≤ X := small_step hk (by positivity) D.Xone hMX
  unfold BH
  refine le_trans (weighted_bound D.Vone hw (mul_pos hK hL).le hβ _ ?_) ?_
  swap
  · rw [mul_assoc K L,mul_assoc K H]
    exact mul_le_mul_of_nonneg_left (minor_scale hk D.Xone D.hHlo) hK.le
  intro v hv
  obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv
  have hvV : (v:ℝ) ≤ V := (Nat.cast_le.mpr hv₂).trans (Nat.floor_le hV.le)
  refine norm_avg_le fun i => ?_
  have hi : ((F v).ℓ i:ℝ) ≤ M * (v:ℝ)^h.natDegree := by exact_mod_cast hstep v hv i
  have hiX := hi.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hvV _) (Nat.cast_nonneg M)).trans hsmall)
  refine (hminor (n₀ := n₀) D.hX D.Hpos ((F v).lt i) hiX hm).trans ?_
  have he : ((F v).ℓ i:ℝ)^α ≤ (M:ℝ)^α * (v:ℝ)^β := by
    refine (rpow_le_rpow (by positivity) hi hα).trans_eq ?_
    rw [mul_rpow (by positivity) (by positivity),← rpow_natCast_mul (by positivity)]
    unfold β α
    rw [mul_one_div]
  rw [mul_assoc B]
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ B * L by positivity)).trans_eq
    (by unfold K; ring)

end Intersective.SectionFour
