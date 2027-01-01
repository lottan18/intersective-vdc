import Intersective.Classification

/-! # The exponent when the symmetry condition fails -/
noncomputable section
open Filter Finset Polynomial Real
open scoped Topology
namespace Intersective

variable {F : Set ℤ} {N : ℕ} {h : ℤ[X]} {α β : ℝ}

theorem D_pos (hf : 0 ∉ F) (hN : 0 < N) : 0 < D F N := by
  have hm : ({1} : Finset ℕ) ∈ candidates F N := mem_candidates.mpr
    ⟨by simp [show 1 ≤ N from hN], by simp [Avoids,hf]⟩
  exact lt_of_lt_of_le (by simp : 0 < ({1} : Finset ℕ).card) (le_sup hm)

theorem delta_pos (hf : 0 ∉ F) (hN : 0 < N) : 0 < delta F N := by
  have hd : 0 < (D F N : ℝ) := Nat.cast_pos.mpr (D_pos hf hN)
  exact pos_of_mul_pos_right (hd.trans_le (vdc_bound F N hN)) (by positivity)

def deltaExponent (F : Set ℤ) (N : ℕ) : ℝ :=
  log (1 / delta F N) / log N

lemma exponent_as_power {f : ℕ → ℝ}
    (hf : ∀ᶠ N in atTop, 0 < f N)
    (ht : Tendsto (fun N : ℕ => log (1 / f N) / log N) atTop (𝓝 α)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, f N = (N : ℝ)^(-α + e N) := by
  have h := tendsto_const_nhds (x := α) |>.sub ht
  rw [sub_self] at h
  refine ⟨_,h,?_⟩
  filter_upwards [hf,eventually_gt_atTop 1] with N hn hN
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  rw [Real.rpow_def_of_pos (by linarith : 0 < (N:ℝ)),← add_sub_assoc,neg_add_cancel,zero_sub,
    mul_neg,mul_div_cancel₀ _ (log_pos hN').ne',one_div,Real.log_inv,neg_neg,exp_log hn]

theorem delta_as_power (hf : 0 ∉ F)
    (hb : Tendsto (deltaExponent F) atTop (𝓝 β)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, delta F N = (N:ℝ)^(-β + e N) :=
  exponent_as_power ((eventually_gt_atTop 0).mono fun _ hN => delta_pos hf hN) hb

/-- The lower bound of Theorem 1(i) dominates every negative power. -/
theorem failure_dominates_power (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (hs : ¬SeriesSymmetry h)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(-ε) ≤ delta (values h) N := by
  obtain ⟨_,B,_,hB,hb⟩ := failure_bounds hk hi hs
  filter_upwards [hb,sharpScale_small (div_pos he hB),eventually_gt_atTop 0] with N hl hu hN
  refine le_trans ?_ hl.1
  rw [Real.rpow_def_of_pos (by positivity),exp_le_exp]
  have hb' := mul_le_mul_of_nonneg_left hu hB.le
  rw [← mul_assoc,mul_div_cancel₀ _ hB.ne'] at hb'
  linarith only [hb']

theorem failure_delta_exponent (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (hs : ¬SeriesSymmetry h) :
    Tendsto (deltaExponent (values h)) atTop (𝓝 0) := by
  have hf : 0 ∉ values h := fun hx => hx.1 rfl
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hd := delta_pos hf (show 0 < N by omega)
    apply lt_of_lt_of_le ha
    apply div_nonneg _ (log_nonneg (by exact_mod_cast hN.le : 1 ≤ (N:ℝ)))
    apply log_nonneg
    exact (le_div_iff₀ hd).mpr (by simpa using delta_le (witness_one (values h) N))
  · intro a ha
    filter_upwards [failure_dominates_power hk hi hs (half_pos ha),
      eventually_gt_atTop 1] with N hb hN
    have hn : 1 < (N:ℝ) := by exact_mod_cast hN
    have hp : 0 < (N:ℝ) := by linarith
    have hh := Real.log_le_log (by positivity) hb
    rw [Real.log_rpow hp] at hh
    apply lt_of_le_of_lt _ (half_lt_self ha)
    rw [deltaExponent,one_div,Real.log_inv,div_le_iff₀ (log_pos hn)]
    linarith only [hh]

theorem failure_small_exponent (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (hs : ¬SeriesSymmetry h) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, delta (values h) N = (N:ℝ)^(-e N) := by
  obtain ⟨e,he,hh⟩ := delta_as_power (F:=values h) (fun hx => hx.1 rfl) (failure_delta_exponent hk hi hs)
  refine ⟨fun N => -e N,by simpa using he.neg,?_⟩
  simpa using hh

end Intersective
