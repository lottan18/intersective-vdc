import Intersective.SeriesLimits
import Intersective.ExamplesBasic

/-! # The comparison at the end of the introduction, conditional on the bound for D -/
noncomputable section
open Filter Polynomial Real
open scoped Topology
namespace Intersective

variable {h : ℤ[X]} {c ε : ℝ}

/-- Combine a power saving for D with a lower estimate for δ. -/
theorem power_separation (hu : DiffBound h c)
    (hl : ∀ᶠ N : ℕ in atTop, (N:ℝ)^(-ε) ≤ delta (values h) N) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      A * (N:ℝ)^(c - ε) ≤ (N:ℝ) * delta (values h) N / D (values h) N := by
  obtain ⟨C,hC,hb⟩ := hu
  refine ⟨C⁻¹,inv_pos.mpr hC,?_⟩
  filter_upwards [hl,hb,eventually_gt_atTop 0] with N hlo hhi hN
  have hn : 0 < (N:ℝ) := by positivity
  have hd := D_pos (F := values h) (fun hx => hx.1 rfl) hN
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
  refine (mul_le_mul_of_nonneg_left hhi (by positivity)).trans ?_
  calc
    _ = (N:ℝ)^(c-ε) * (N:ℝ)^(1-c) := by field_simp
    _ = (N:ℝ) * (N:ℝ)^(-ε) := by
      rw [← Real.rpow_add hn,show c-ε+(1-c) = 1 + -ε by ring,Real.rpow_add hn,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo hn.le

/-- Failure of symmetry gives a gap against any power saving for D. -/
theorem failure_separation (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (hs : ¬SeriesSymmetry h)
    (hc : 0 < c) (hu : DiffBound h c) :
    ¬ StrongVdC h ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      A * (N:ℝ)^(c/2) ≤ (N:ℝ) * delta (values h) N / D (values h) N := by
  refine ⟨mt (strong_vdc_iff hk hi).mp hs,?_⟩
  simpa only [sub_half] using power_separation hu (failure_dominates_power hk hi hs (half_pos hc))

/-- Square of any nonconstant intersective polynomial. -/
theorem square_delta_exponent (hd : 0 < h.natDegree) (hi : Counting.IsIntersective h) :
    Tendsto (deltaExponent (values (h^2))) atTop (𝓝 0) := by
  obtain ⟨hs,hn,_⟩ := Examples.square_of_intersective hi
  exact failure_delta_exponent (by rw [natDegree_pow]; omega) hs hn

theorem even_power_delta_exponent {m : ℕ} (hm : 0 < m) :
    Tendsto (deltaExponent (values (X^(2*m)))) atTop (𝓝 0) := by
  rw [Nat.mul_comm 2 m,pow_mul]
  apply square_delta_exponent (by simpa using hm)
  exact Examples.intersective_of_integer_root (z := 0) (by simp [hm.ne'])

end Intersective
