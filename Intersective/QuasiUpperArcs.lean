import Intersective.QuasiCN
import Intersective.QuasiUpperTrim
import Intersective.QuasiUpperMajor
import Intersective.QuasiMinorDefs

/-! # Supplying the circle-method criterion with the Section 6 sums

At θ = 0 the normalized complete sum is one. The main term there is
therefore a positive constant times H, allowing all estimates to be
written relative to the value at zero.
-/
noncomputable section
open Filter Finset Real Polynomial
namespace Intersective

private theorem major_re_lower {B M : ℂ} {E : ℝ} (h : ‖B - M‖ ≤ E) :
    M.re - E ≤ B.re := by
  have t := (neg_le_abs (B - M).re).trans ((Complex.abs_re_le_norm _).trans h)
  rw [Complex.sub_re] at t
  linarith

private theorem scale_error {A B H c E t : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hc : 0 < c) (hE : 0 ≤ E) (ht : c/2 * H ≤ t) (hB : B / (c/2) ≤ A) :
    B * H * E ≤ A * E * t := by
  have hh := (div_le_iff₀ (half_pos hc)).mp hB
  calc
    _ ≤ A * (c/2) * H * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hH) hE
    _ = A * E * (c/2 * H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (mul_nonneg hA hE)

/-- Assembly using the minor arc estimate for the same real cutoffs as
the major arc estimate. The prescribed lower cutoff n₀ works for all N. -/
theorem quasi_arcs_of_minor (h : ℤ[X]) (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) (hi : Counting.IsIntersective h)
    (minor : ∃ B : ℝ, 0 < B ∧ ∀ {X H θ σ : ℝ} {n₀ : ℕ},
      2 ≤ X → 0 < H → X ^ (1 - 1/(48*(h.natDegree:ℝ)^2)) ≤ H → 0 ≤ σ →
      ¬quasiMajorArc h X θ →
      ‖quasiB h hi n₀ (quasiV h.natDegree X) σ X H θ‖ ≤ B * H * quasiErr h.natDegree X) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ A c₀ b : ℝ, 0 < A ∧ 0 < c₀ ∧ 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      let k := h.natDegree
      let X := quasiX h N
      let V := quasiV k X
      let H := quasiH k X (log N)
      let σ := c₀ / (log N)^(1/(k:ℝ))
      let S := quasiB h hi n₀ V σ X H
      QuasiCut h N b ∧ SupportedReal (values h) N S ∧ 0 < (S 0).re ∧
      ∀ θ, QuasiArc A (quasiErr k X) (V^(-(σ/2)))
        ((quasiQ k (log N))^(-(σ/(2*k)))) (S 0).re (S θ).re := by
  obtain ⟨n₀,hn₀,hs⟩ := quasi_support_range h hk ha
  obtain ⟨D,hD,hmajor⟩ := quasi_major_average h hk ha hi n₀
  obtain ⟨B,_,hminor⟩ := minor
  obtain ⟨c,hc,hint⟩ := quasiIntegral_bound h hk
  obtain ⟨b,hb,hcut⟩ := choose_quasi_cut h hk ha
  let C := (h.natDegree:ℝ) * max ((h.natDegree:ℝ)+1) ((h.natDegree:ℝ)^3)
  have hCN : ChenNechaev h.natDegree C := chenNechaev (by omega)
  obtain ⟨c₀,hc₀,hrange⟩ := choose_quasi_range hk (by unfold C; positivity : 0 ≤ C) hb
  let A := max (max 2 (h.leadingCoeff.natAbs:ℝ)) (max (D/(c/2)) (B/(c/2)))
  have hA2 : 2 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA : 0 < A := by linarith
  have hAa : (h.leadingCoeff.natAbs:ℝ) ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hAD : D/(c/2) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAB : B/(c/2) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨n₀,hn₀,A,c₀,b,hA,hc₀,hb,?_⟩
  filter_upwards [hcut,hrange,(quasiErr_tendsto h hk ha).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < c/2 / D))] with N hcutN hR he
  let X := quasiX h N
  let k := h.natDegree
  let H := quasiH k X (log N)
  let V := quasiV k X
  let σ := c₀ / (log N)^(1/(k:ℝ))
  let E := quasiErr k X
  let S := quasiB h hi n₀ V σ X H
  have he0 : 0 < E := rpow_pos_of_pos hcutN.Xpos _
  have hH : 0 < H := hcutN.Hpos
  have hσ : 0 < σ := hR.sigma.1
  have hV : 0 < ⌊V⌋₊ := Nat.floor_pos.mpr hcutN.Vone
  have hY : (1:ℝ) ≤ (h.leadingCoeff:ℝ) * X^(2/3:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ h.leadingCoeff from ha))
      (one_le_rpow hcutN.Xone (by norm_num))
  obtain ⟨hi0,hI⟩ := hint H hH
  have hmass : c/2 * H ≤ (S 0).re := by
    have hz := hmajor hcutN hσ.le 0 1 0 (by simpa using hY)
      (by simp; exact rpow_nonneg hcutN.Xpos.le _)
    change ‖S (((0:ℤ):ℝ)/((1:ℕ):ℝ) + 0) -
      quasiC h hi ⌊V⌋₊ σ 0 1 * quasiIntegral h H 0‖ ≤ D * H * E at hz
    rw [Int.cast_zero, zero_div, zero_add, quasiC_zero h hi hV, one_mul] at hz
    have hlow := major_re_lower hz
    rw [hi0] at hlow
    have he' : E * D ≤ c/2 := (le_div_iff₀ hD).mp he.le
    linarith [mul_le_mul_of_nonneg_right he' hH.le]
  have hpos := (mul_pos (half_pos hc) hH).trans_le hmass
  refine ⟨hcutN,quasiB_support h hi hn₀ (hs N) V σ H,hpos,?_⟩
  intro θ
  change QuasiArc A E (V^(-(σ/2))) ((quasiQ k (log N))^(-(σ/(2*k)))) (S 0).re (S θ).re
  by_cases hθ : quasiMajorArc h X θ
  · right
    obtain ⟨a,q,hq,hcop,hqx,hη⟩ := hθ
    let : NeZero q := ⟨Nat.ne_of_gt hq⟩
    let η := θ - (a:ℝ)/q
    obtain ⟨Z,z,ht,hz,hsec⟩ := hR.complete_cut hcutN hi hCN hcop
      (hcutN.denominator hq hqx)
    have hmain := hmajor hcutN hσ.le a q η hqx hη
    change ‖S ((a:ℝ)/q + η) - quasiC h hi ⌊V⌋₊ σ a q * quasiIntegral h H η‖ ≤ D * H * E
      at hmain
    rw [show (a:ℝ)/q + η = θ by unfold η; ring] at hmain
    refine ⟨quasiC h hi ⌊V⌋₊ σ a q,Z,quasiIntegral h H η,z,
      major_re_lower (hmain.trans (scale_error hA.le hH.le hc he0.le hmass hAD)),
      (hI η).1.trans ?_,(hI η).2,ht,hsec.trans ?_,hz⟩
    · exact (show c * H ≤ A * (c/2 * H) by
        nlinarith [mul_le_mul_of_nonneg_right hA2 (mul_pos (half_pos hc) hH).le]).trans
          (mul_le_mul_of_nonneg_left hmass hA.le)
    · exact mul_le_mul_of_nonneg_right hAa (by unfold quasiQ; positivity)
  · left
    have hm : ‖S θ‖ ≤ B * H * E :=
      hminor hcutN.hX hH hcutN.hHlo hσ.le hθ
    have h := (Complex.abs_re_le_norm (S θ)).trans
      (hm.trans (scale_error hA.le hH.le hc he0.le hmass hAB))
    rw [neg_mul]
    exact (abs_le.mp h).1

/-- Forget the specific progressions and retain only the data needed
by the circle-method criterion. -/
theorem quasi_inputs_of_minor (h : ℤ[X]) (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) (hi : Counting.IsIntersective h)
    (minor : ∃ B : ℝ, 0 < B ∧ ∀ {X H θ σ : ℝ} {n₀ : ℕ},
      2 ≤ X → 0 < H → X ^ (1 - 1/(48*(h.natDegree:ℝ)^2)) ≤ H → 0 ≤ σ →
      ¬quasiMajorArc h X θ →
      ‖quasiB h hi n₀ (quasiV h.natDegree X) σ X H θ‖ ≤ B * H * quasiErr h.natDegree X) :
    QuasiInputs h := by
  obtain ⟨n₀,_,A,c₀,b,hA,hc₀,hb,hest⟩ := quasi_arcs_of_minor h hk ha hi minor
  refine ⟨A,c₀,b,hA,hc₀,hb,?_⟩
  filter_upwards [hest] with N hN
  obtain ⟨D,⟨w,hw⟩,hpos,harc⟩ := hN
  refine ⟨_,_,D.Vpos,D.Xpos,D.Vlog,D.hXL,w,?_,?_⟩
  · rw [hw]
    exact hpos
  · intro θ
    rw [hw,hw]
    exact harc θ

end Intersective
