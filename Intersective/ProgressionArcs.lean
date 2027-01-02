import Intersective.ProgressionMinor
import Intersective.PowerCircle
import Intersective.Bourgain

/-! # The two arc estimates relative to the value at zero

The major arc at 0/1 gives a positive lower bound for B_H(0).
The constants do not depend on the weights or the progressions,
provided the common bound for the steps is fixed.
-/
noncomputable section
open Filter Finset Real Polynomial
namespace Intersective.SectionFour

def majorIndices (Y : ℝ) : Finset (ℕ × ℕ) :=
  ((range ⌊Y⌋₊) ×ˢ (Icc 1 ⌊Y⌋₊)).filter (fun x => x.1 < x.2 ∧ x.1.Coprime x.2)

theorem mem_majorIndices {Y : ℝ} (hY : 0 ≤ Y) (i : ℕ × ℕ) :
    i ∈ majorIndices Y ↔ 0 < i.2 ∧ i.1 < i.2 ∧ i.1.Coprime i.2 ∧ (i.2 : ℝ) ≤ Y := by
  simp only [majorIndices,mem_filter,mem_product,mem_range,mem_Icc,Nat.le_floor_iff hY]
  constructor
  · exact fun ⟨⟨_,hl,hu⟩,hlt,hcop⟩ => ⟨hl,hlt,hcop,hu⟩
  · exact fun ⟨hl,hlt,hcop,hu⟩ =>
      ⟨⟨hlt.trans_le ((Nat.le_floor_iff hY).mpr hu),hl,hu⟩,hlt,hcop⟩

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

private theorem real_div_nat (z J : ℂ) (q : ℕ) :
    (z / (q:ℂ) * J).re = (z*J).re / q := by
  rw [div_mul_eq_mul_div, ← Complex.ofReal_natCast,Complex.div_ofReal_re]

/-- The uniform estimates needed in Proposition 4.3. -/
theorem arcs {h : ℤ[X]} {M : ℕ} (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) (hM : 0 < M) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      let X := quasiX h N
      let H := quasiH h.natDegree X (log N)
      let V := quasiV h.natDegree X
      let S := majorIndices ((h.leadingCoeff:ℝ) * X^(2/3:ℝ))
      1 ≤ V ∧ S.Nonempty ∧ (∀ i ∈ S, 0 < i.2) ∧
      ∀ (F : Family) (w : ℕ → ℝ), Bounded h.natDegree M V F → Weights V w →
        let P := BH h F n₀ V w X H
        let C := fun i : ℕ × ℕ => globalC h F ⌊V⌋₊ w i.1 i.2
        SupportedReal (values h) N P ∧ 0 < (P 0).re ∧
        ∀ θ : ℝ, PowerArc S C A (quasiErr h.natDegree X) (P 0).re (P θ).re := by
  classical
  obtain ⟨n₀,hn₀,hs⟩ := quasi_support_range h hk ha
  obtain ⟨D,hD,hmajor⟩ := major_average hk ha hM n₀
  obtain ⟨B,_,hminor⟩ := minor_average hk ha (bourgainWeyl hk) hM
  obtain ⟨c,hc,hint⟩ := quasiIntegral_bound h hk
  obtain ⟨b,_,hcut⟩ := choose_quasi_cut h hk ha
  let A := max 2 (max (D/(c/2)) (B/(c/2)))
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA : 0 < A := by linarith
  have hAD : D/(c/2) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAB : B/(c/2) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨n₀,hn₀,A,hA,?_⟩
  filter_upwards [hcut,hminor,(quasiErr_tendsto h hk ha).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < c/2 / D))] with N hcutN hm he
  let X := quasiX h N
  let k := h.natDegree
  let H := quasiH k X (log N)
  let V := quasiV k X
  let E := quasiErr k X
  let Y := (h.leadingCoeff:ℝ) * X^(2/3:ℝ)
  let S := majorIndices Y
  have hX : 0 < X := hcutN.Xpos
  have he0 : 0 < E := rpow_pos_of_pos hX _
  have hH : 0 < H := hcutN.Hpos
  have hV : 0 < V := hcutN.Vpos
  have hY : 1 ≤ Y :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ h.leadingCoeff from ha))
      (one_le_rpow hcutN.Xone (by norm_num))
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  refine ⟨hcutN.Vone,⟨(0,1),(mem_majorIndices hY0 _).mpr (by simpa using hY)⟩,
    fun i hi => ((mem_majorIndices hY0 i).mp hi).1,?_⟩
  intro F w hstep hw P C
  obtain ⟨hi0,hI⟩ := hint H hH
  have hmass : c/2 * H ≤ (P 0).re := by
    have hz := hmajor hcutN hstep hw 0 1 0 (by simpa only [Nat.cast_one] using hY)
      (by simp; exact rpow_nonneg hcutN.Xpos.le _)
    change ‖P (((0:ℤ):ℝ)/((1:ℕ):ℝ) + 0) -
      globalC h F ⌊V⌋₊ w 0 1 / ((1:ℕ):ℂ) * quasiIntegral h H 0‖ ≤ D * H * E at hz
    rw [Int.cast_zero,zero_div,zero_add,globalC_zero h F hw,
      Nat.cast_one,div_one,one_mul] at hz
    have hlow := major_re_lower hz
    rw [hi0] at hlow
    have he' : E * D ≤ c/2 := (le_div_iff₀ hD).mp he.le
    linarith [mul_le_mul_of_nonneg_right he' hH.le]
  refine ⟨BH_support h F hn₀ (hs N) V w H,(mul_pos (half_pos hc) hH).trans_le hmass,?_⟩
  intro θ
  by_cases hθ : quasiMajorArc h X θ
  · right
    obtain ⟨a,q,hq,hcop,hqx,hη⟩ := hθ
    let : NeZero q := ⟨Nat.ne_of_gt hq⟩
    let η := θ - (a:ℝ)/q
    obtain ⟨r,hr,hrq,heq⟩ := globalC_reduce h F ⌊V⌋₊ w a q hcop
    have hmain := hmajor hcutN hstep hw a q η hqx hη
    change ‖P ((a:ℝ)/q + η) - globalC h F ⌊V⌋₊ w a q / q * quasiIntegral h H η‖ ≤ D * H * E
      at hmain
    rw [show (a:ℝ)/q + η = θ by unfold η; ring,← heq] at hmain
    refine ⟨(r,q),(mem_majorIndices hY0 _).mpr ⟨hq,hr,hrq,hqx⟩,quasiIntegral h H η,
      ?_,(hI η).1.trans ?_,(hI η).2⟩
    · rw [← real_div_nat]
      exact major_re_lower (hmain.trans (scale_error hA.le hH.le hc he0.le hmass hAD))
    · exact (show c * H ≤ A * (c/2 * H) by
        nlinarith [mul_le_mul_of_nonneg_right hA2 (mul_pos (half_pos hc) hH).le]).trans
          (mul_le_mul_of_nonneg_left hmass hA.le)
  · left
    have hminor' : ‖P θ‖ ≤ B * H * E := hm hcutN hstep hw hθ
    have h := (Complex.abs_re_le_norm (P θ)).trans
      (hminor'.trans (scale_error hA.le hH.le hc he0.le hmass hAB))
    rw [neg_mul]
    exact (abs_le.mp h).1

end Intersective.SectionFour
