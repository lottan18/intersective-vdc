import Intersective.QuasiUpperSupport

/-! # Asymptotic estimates at the manuscript's cutoffs

A single positive b depending only on k gives lower bounds for both
log X and log V in terms of log N.
-/
noncomputable section
open Filter Real Polynomial
namespace Intersective

structure QuasiCut (h : ℤ[X]) (N : ℕ) (b : ℝ) : Prop where
  hk : 2 ≤ h.natDegree
  ha : 0 < h.leadingCoeff
  hN : 0 < N
  hL : 2 * (2:ℝ)^h.natDegree ≤ log N
  hX : 2 ≤ quasiX h N
  hXL : b * log N ≤ log (quasiX h N)
  Vlog : b * log N ≤ log (quasiV h.natDegree (quasiX h N))
  hHlo : (quasiX h N) ^ (1 - 1/(48*(h.natDegree:ℝ)^2)) ≤
    quasiH h.natDegree (quasiX h N) (log N)
  hHhi : quasiH h.natDegree (quasiX h N) (log N) ≤ (⌊quasiX h N⌋₊:ℝ)

theorem quasiX_tendsto (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff) :
    Tendsto (quasiX h) atTop atTop := by
  have hp : 0 < (h.natDegree:ℝ) := by exact_mod_cast (show 0 < h.natDegree by omega)
  have ha' : 0 < (h.leadingCoeff:ℝ) := by exact_mod_cast ha
  exact (tendsto_rpow_atTop (by positivity : 0 < 1 / (h.natDegree:ℝ))).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity : 0 < 2 * (h.leadingCoeff:ℝ)))

theorem quasiErr_tendsto (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff) :
    Tendsto (fun N => quasiErr h.natDegree (quasiX h N)) atTop (nhds 0) := by
  have hp : 0 < (h.natDegree:ℝ) := by exact_mod_cast (show 0 < h.natDegree by omega)
  exact (tendsto_rpow_neg_atTop (by positivity)).comp (quasiX_tendsto h hk ha)

private theorem log_X_lower (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff)
    {N : ℕ} (hN : 0 < N) (hL : 2 * log (2 * (h.leadingCoeff:ℝ)) ≤ log N) :
    1/(2*(h.natDegree:ℝ)) * log N ≤ log (quasiX h N) := by
  have hp : 0 < (h.natDegree:ℝ) := by exact_mod_cast (show 0 < h.natDegree by omega)
  have ha' : 0 < (h.leadingCoeff:ℝ) := by exact_mod_cast ha
  rw [quasiX, log_rpow (by positivity), log_div (by positivity) (by positivity)]
  field_simp
  linarith

private theorem smoothing_bounds {k X L c : ℝ} (hk : 2 ≤ k) (hX : 2 ≤ X) (hL : 1 ≤ L)
    (hx : c * L ≤ log X) (hlo : log L ≤ 1/(48*k^2)*c*L) (hhi : 2 ≤ L^(2/k)) :
    X^(1 - 1/(48*k^2)) ≤ X / L^(2/k) ∧ X / L^(2/k) ≤ (⌊X⌋₊:ℝ) := by
  have hk0 : 0 < k := by linarith
  have hl : 0 < L := by linarith
  have hx0 : 0 < X := by linarith
  constructor
  · have hpow : L^(2/k) ≤ X^(1/(48*k^2)) := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_rpow hl, log_rpow hx0]
      have h2k := div_le_one_of_le₀ hk hk0.le
      exact (mul_le_of_le_one_left (log_nonneg hL) h2k).trans (hlo.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hx (by positivity)))
    rw [rpow_sub hx0, rpow_one]
    exact div_le_div_of_nonneg_left hx0.le (by positivity) hpow
  · exact (div_le_div_of_nonneg_left hx0.le (by norm_num) hhi).trans
      (by linarith [Nat.lt_floor_add_one X])

theorem choose_quasi_cut (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, QuasiCut h N b := by
  let k : ℝ := h.natDegree
  have hk2 : 2 ≤ k := by unfold k; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < 2*k-1 := by linarith
  let c := 1/(2*k)
  let δ := 1/(2*k*(2*k-1))
  have hc : 0 < c := by unfold c; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hX := quasiX_tendsto h hk ha
  have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hr : 0 < 1/(48*k^2)*c := by positivity
  refine ⟨δ*c, mul_pos hδ hc, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (2 * (2:ℝ)^h.natDegree)),
    hlog.eventually (eventually_ge_atTop (2 * log (2 * (h.leadingCoeff:ℝ)))),
    hX.eventually (eventually_ge_atTop 2),
    hlog.eventually (Real.isLittleO_log_id_atTop.def hr),
    hlog.eventually ((tendsto_rpow_atTop (by positivity : 0 < 2/k)).eventually
      (eventually_ge_atTop 2))] with N hN hl hL hlx hX2 hlo hhi
  have hl0 : 0 ≤ log N := by linarith
  have hx : c * log N ≤ log (quasiX h N) := log_X_lower h hk ha hN hlx
  have hv : δ*c * log N ≤ log (quasiV h.natDegree (quasiX h N)) := by
    rw [quasiV, log_rpow (by linarith : 0 < quasiX h N), mul_assoc]
    exact mul_le_mul_of_nonneg_left hx hδ.le
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hl0, abs_of_nonneg (log_nonneg hl)] at hlo
  have hH := smoothing_bounds hk2 hX2 hl hx hlo hhi
  exact ⟨hk,ha,hN,hL,hX2,
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hc.le hδ1) hl0).trans hx,
    hv,hH.1,hH.2⟩

end Intersective
