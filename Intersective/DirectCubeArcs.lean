import Intersective.DirectCubeGlobal
import Intersective.DirectCubeLocal
import Intersective.DirectCubeWitness
import Intersective.QuasiUpper

/-! # Section 3. Major and minor arcs for the cubic dilations -/
noncomputable section
open Finset Filter Real Polynomial
namespace Intersective.DirectCube

/-- The value of the normalized complete sum at a small denominator is
nonnegative. This includes all prime powers at most V. -/
theorem nonnegative {V q : ℕ} [NeZero q] {a : ℤ} (hc : a.natAbs.Coprime q) (hv : q ≤ V) :
    0 ≤ (quasiC (X^3) intersective V (1/6) a q).re := by
  obtain ⟨z,hz,he⟩ := complete_small factors hc hv
  rwa [he, Complex.ofReal_re]

/-- The truncation cost V^(-1/6) q^ε is at most X^(-1/360)
for the choice ε = 1/360, since V = X^(1/30) and q ≤ X. -/
private theorem complete_cut :
    ∃ L : ℝ, 0 < L ∧ ∀ {Y : ℝ}, 1 ≤ Y → ∀ {a : ℤ} {q : ℕ} [NeZero q],
      a.natAbs.Coprime q → (q:ℝ) ≤ Y^(2/3:ℝ) → ∃ z : ℝ, 0 ≤ z ∧
        ‖quasiC (X^3) intersective ⌊quasiV 3 Y⌋₊ (1/6) a q - (z:ℂ)‖ ≤
          L * Y^(-(1/360:ℝ)) := by
  obtain ⟨L,hL,h⟩ := complete factors (by norm_num : (0:ℝ) < 1/360)
  have hL' := zero_lt_one.trans_le hL
  refine ⟨L,hL',fun {Y} hY {a q} _ hc hq => ?_⟩
  have hY' := zero_lt_one.trans_le hY
  obtain ⟨z,hz,he⟩ := h (V:=quasiV 3 Y) (by unfold quasiV; positivity) hc
  refine ⟨z,hz,he.trans ?_⟩
  have hq' := rpow_le_rpow (Nat.cast_nonneg q)
    (hq.trans (rpow_le_self_of_one_le hY (by norm_num))) (by norm_num : (0:ℝ) ≤ 1/360)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hL'.le
  refine (mul_le_mul_of_nonneg_left hq' (by unfold quasiV; positivity :
    0 ≤ (quasiV 3 Y)^(-(1/6:ℝ)))).trans_eq ?_
  rw [quasiV, ← rpow_mul hY'.le, ← rpow_add hY']
  norm_num

private theorem real_lower {B M : ℂ} {E : ℝ} (h : ‖B - M‖ ≤ E) :
    M.re - E ≤ B.re := by
  have t := (neg_le_abs (B - M).re).trans ((Complex.abs_re_le_norm _).trans h)
  rw [Complex.sub_re] at t
  linarith

/-- Replace the complete sum by the nonnegative real product. -/
private theorem main_lower {C I : ℂ} {z E J : ℝ} (hz : 0 ≤ z) (he : ‖C - z‖ ≤ E)
    (hI : ‖I‖ ≤ J) (ha : |I.arg| < π/6) :
    -(E * J) ≤ (C * I).re := by
  have hi := Complex.abs_arg_le_pi_div_two_iff.mp (show |I.arg| ≤ π/2 by
    linarith [pi_pos])
  have hh := real_lower (B:=C*I) (M:=(z:ℂ)*I) (E:=E*J) (by
    rw [← sub_mul, norm_mul]
    exact mul_le_mul he hI (norm_nonneg _) ((norm_nonneg _).trans he))
  rw [Complex.re_ofReal_mul] at hh
  linarith [mul_nonneg hz hi]

/-- The mass at zero is ≫ H and the real part everywhere is at least
−O(H X^(-1/360)). The chosen weight is b_d = d^(-1/6) throughout. -/
theorem arcs :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      let Y := quasiX (X^3) N
      let V := quasiV 3 Y
      let H := quasiH 3 Y (log N)
      let B := witness V Y H
      0 < H ∧ c * H ≤ (B 0).re ∧
        ∀ θ, -(A * H * Y^(-(1/360:ℝ))) ≤ (B θ).re := by
  let h : ℤ[X] := X^3
  have hk : h.natDegree = 3 := natDegree_X_pow 3
  have hk' : 2 ≤ h.natDegree := by omega
  have ha : h.leadingCoeff = 1 := leadingCoeff_X_pow 3
  have ha' : 0 < h.leadingCoeff := by rw [ha]; norm_num
  obtain ⟨D,hD,hmajor⟩ := quasi_major_average h hk' ha' intersective 1
  obtain ⟨B,hB,hminor⟩ := quasi_minor_average h hk' ha' intersective (bourgainWeyl hk')
  obtain ⟨c,hc,hint⟩ := quasiIntegral_bound h hk'
  obtain ⟨b,_,hcut⟩ := choose_quasi_cut h hk' ha'
  obtain ⟨L,hL,hcomplete⟩ := complete_cut
  refine ⟨c/2, L*c+D+B, half_pos hc, by positivity, ?_⟩
  filter_upwards [hcut,(quasiErr_tendsto h hk' ha').eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < c/2 / D))] with N hcutN he
  let Y := quasiX h N
  let V := quasiV h.natDegree Y
  let H := quasiH h.natDegree Y (log N)
  let P := quasiB h intersective 1 V (1/6) Y H
  let E := quasiErr h.natDegree Y
  let F := Y^(-(1/360:ℝ))
  have hY : 0 < Y := hcutN.Xpos
  have hH : 0 < H := hcutN.Hpos
  have hV : 0 < ⌊V⌋₊ := Nat.floor_pos.mpr hcutN.Vone
  have hσ : (0:ℝ) ≤ 1/6 := by norm_num
  have hF : 0 < F := by unfold F; positivity
  have hE : E ≤ F := by
    unfold E quasiErr F
    exact rpow_le_rpow_of_exponent_le hcutN.Xone (by rw [hk]; norm_num)
  have hbound : (1:ℝ) ≤ (h.leadingCoeff:ℝ)*Y^(2/3:ℝ) := by
    rw [ha,Int.cast_one,one_mul]
    exact one_le_rpow hcutN.Xone (by norm_num)
  obtain ⟨hi0,hI⟩ := hint H hH
  have hw : witness (quasiV 3 Y) Y (quasiH 3 Y (log N)) = P := by
    funext θ
    rw [witness_eq _ _ _ _ hY.le]
    unfold P H V
    rw [hk]
  dsimp only
  rw [hw,show quasiH 3 Y (log N) = H by unfold H; rw [hk]]
  refine ⟨hH,?_,?_⟩
  · have hz := hmajor hcutN hσ 0 1 0 (by simpa using hbound)
      (by simp; exact rpow_nonneg hcutN.Xpos.le _)
    change ‖P (((0:ℤ):ℝ)/((1:ℕ):ℝ) + 0) -
      quasiC h intersective ⌊V⌋₊ (1/6) 0 1 * quasiIntegral h H 0‖ ≤ D * H * E at hz
    rw [Int.cast_zero,zero_div,zero_add,quasiC_zero h intersective hV,one_mul] at hz
    have hlow := real_lower hz
    rw [hi0] at hlow
    have he' : E * D ≤ c/2 := (le_div_iff₀ hD).mp he.le
    change c / 2 * H ≤ (P 0).re
    linarith [mul_le_mul_of_nonneg_right he' hH.le]
  intro θ
  change -((L*c+D+B)*H*F) ≤ (P θ).re
  by_cases hθ : quasiMajorArc h Y θ
  · obtain ⟨a,q,hq,hcop,hqx,hη⟩ := hθ
    let : NeZero q := ⟨Nat.ne_of_gt hq⟩
    let η := θ - (a:ℝ)/q
    obtain ⟨z,hz,ht⟩ := hcomplete hcutN.Xone hcop (by simpa only [ha,Int.cast_one,one_mul] using hqx)
    rw [show quasiV 3 Y = V by unfold V; rw [hk]] at ht
    have hlow := main_lower hz ht (hI η).1 (integral_arg hH η)
    have hmain := hmajor hcutN hσ a q η hqx hη
    change ‖P ((a:ℝ)/q + η) - quasiC h intersective ⌊V⌋₊ (1/6) a q *
      quasiIntegral h H η‖ ≤ D * H * E at hmain
    rw [show (a:ℝ)/q + η = θ by unfold η; ring] at hmain
    change -(L*F*(c*H)) ≤ (quasiC h intersective ⌊V⌋₊ (1/6) a q *
      quasiIntegral h H η).re at hlow
    linarith only [hlow, real_lower hmain, mul_le_mul_of_nonneg_left hE (mul_pos hD hH).le,
      show 0 ≤ B * H * F by positivity]
  · have hm : ‖P θ‖ ≤ B * H * E := hminor hcutN.hX hH hcutN.hHlo hσ hθ
    have hl := (neg_le_abs (P θ).re).trans ((Complex.abs_re_le_norm _).trans hm)
    linarith only [hl,mul_le_mul_of_nonneg_left hE (mul_pos hB hH).le,
      show 0 ≤ (L*c+D)*H*F by positivity]

end Intersective.DirectCube
