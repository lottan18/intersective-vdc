import Intersective.PrimeCRTBakerHarman

/-! # Appendix B. Partial summation with the exponential weight

We apply Abel summation to the twisted von Mangoldt sum, integrate
the corresponding main term by parts and split the error integral at
N^(2/3), where the Baker–Harman estimate becomes available.
-/

noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical
namespace Intersective.Shifted

variable {M : ℕ}

def damping' (H η t : ℝ) : ℂ := damping H η t * (-1 / (H : ℂ))

theorem damping_hasDerivAt (H η t : ℝ) :
    HasDerivAt (damping H η) (damping' H η t) t := by
  have h := (((hasDerivAt_id' t).neg.div_const H).exp.ofReal_comp).mul_const (quasiPhase (-η))
  unfold damping' damping
  simpa only [Pi.neg_apply, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one, mul_right_comm _ (quasiPhase (-η))] using h

theorem damping_continuous (H η : ℝ) : Continuous (damping H η) :=
  continuous_iff_continuousAt.mpr fun t => (damping_hasDerivAt H η t).continuousAt

theorem damping'_continuous (H η : ℝ) : Continuous (damping' H η) :=
  (damping_continuous H η).mul continuous_const

theorem damping'_bound {H t : ℝ} (hH : 0 < H) (η : ℝ) (ht : 0 ≤ t) :
    ‖damping' H η t‖ ≤ 1 / H := by
  rw [damping', norm_mul, norm_div, norm_neg, norm_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hH]
  exact mul_le_of_le_one_left (by positivity) (damping_le_one hH η ht)

theorem phase_continuous (η : ℝ) : Continuous (fun t : ℝ => quasiPhase (η*t)) := by
  unfold quasiPhase
  fun_prop

private theorem rawIntegral_continuous (χ : DirichletCharacter ℂ M) (η : ℝ) :
    Continuous (rawIntegral χ η) := by
  unfold rawIntegral
  by_cases h : χ = 1
  · simp only [h, ite_true]
    have hc := phase_continuous η
    refine continuous_iff_continuousAt.mpr fun t => HasDerivAt.continuousAt (f' := quasiPhase (η*t)) ?_
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  · simp only [ite_eq_right h]
    exact continuous_const

private theorem integrable_damping'_partial (χ : DirichletCharacter ℂ M) (H η : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => damping' H η x * rawPartial χ η x) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  exact integrableOn_mul_sum_Icc (rawTerm χ η) ha (damping'_continuous H η).integrableOn_Icc

private theorem integrable_damping'_integral (χ : DirichletCharacter ℂ M) (H η a b : ℝ) :
    IntervalIntegrable (fun x => damping' H η x * rawIntegral χ η x) volume a b :=
  ((damping'_continuous H η).mul (rawIntegral_continuous χ η)).intervalIntegrable _ _

theorem damped_abel (χ : DirichletCharacter ℂ M) (H η : ℝ) {N : ℕ} (hN : 1 ≤ (N : ℝ)) :
    damped N H η χ = damping H η N * rawPartial χ η N -
      ∫ x in (1:ℝ)..(N:ℝ), damping' H η x * rawPartial χ η x := by
  have hder : deriv (damping H η) = damping' H η :=
    funext fun x => (damping_hasDerivAt H η x).deriv
  have h := sum_mul_eq_sub_integral_mul₀ (f := damping H η) (rawTerm χ η)
    (rawTerm_zero χ η) (N:ℝ) (fun x _ => (damping_hasDerivAt H η x).differentiableAt)
    (by rw [hder]; exact (damping'_continuous H η).integrableOn_Icc)
  simpa only [damped, rawPartial, Nat.range_succ_eq_Icc_zero, Nat.floor_natCast, hder,
    intervalIntegral.integral_of_le hN] using h

theorem dampedIntegral_parts (χ : DirichletCharacter ℂ M) (H η N : ℝ) :
    (if χ = 1 then dampedIntegral H η N else 0) =
      damping H η N * rawIntegral χ η N -
        ∫ x in (1:ℝ)..N, damping' H η x * rawIntegral χ η x := by
  by_cases h : χ = 1
  · simp only [ite_eq_left h, rawIntegral, dampedIntegral]
    have hc := phase_continuous η
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (1:ℝ)) (b := N) (u := damping H η) (u' := damping' H η)
      (v := fun x => ∫ t in (1:ℝ)..x, quasiPhase (η*t)) (v' := fun t => quasiPhase (η*t))
      (fun x _ => damping_hasDerivAt H η x)
      (fun x _ => intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)
      ((damping'_continuous H η).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    simpa only [intervalIntegral.integral_same, mul_zero, sub_zero] using h
  · simp [h,rawIntegral]

def abelError (χ : DirichletCharacter ℂ M) (H η x : ℝ) : ℂ :=
  damping' H η x * (rawPartial χ η x - rawIntegral χ η x)

theorem abelError_intervalIntegrable (χ : DirichletCharacter ℂ M) (H η : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (abelError χ H η) volume a b := by
  unfold abelError
  simp only [mul_sub]
  exact (integrable_damping'_partial χ H η ha hab).sub
    (integrable_damping'_integral χ H η a b)

theorem damped_error_identity (χ : DirichletCharacter ℂ M) (H η : ℝ)
    {N : ℕ} (hN : 1 ≤ (N : ℝ)) :
    damped N H η χ - (if χ = 1 then dampedIntegral H η N else 0) =
      damping H η N * (rawPartial χ η N - rawIntegral χ η N) -
        ∫ x in (1:ℝ)..(N:ℝ), abelError χ H η x := by
  rw [damped_abel χ H η hN, dampedIntegral_parts]
  unfold abelError
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub
    (integrable_damping'_partial χ H η zero_le_one hN)
    (integrable_damping'_integral χ H η 1 N)]
  ring


private theorem norm_abelError_interval (χ : DirichletCharacter ℂ M) {H a b D : ℝ} (η : ℝ)
    (hH : 0 < H) (ha : 0 ≤ a) (hab : a ≤ b)
    (hD : ∀ x : ℝ, a ≤ x → x ≤ b → ‖rawPartial χ η x - rawIntegral χ η x‖ ≤ D) :
    ‖∫ x in a..b, abelError χ H η x‖ ≤ (1 / H * D) * b := by
  have hpos := (norm_nonneg _).trans (hD b hab le_rfl)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 1 / H * D) (fun x hx => ?_)).trans ?_
  · rw [Set.uIoc_of_le hab] at hx
    rw [abelError, norm_mul]
    exact mul_le_mul (damping'_bound hH η (ha.trans hx.1.le)) (hD x hx.1.le hx.2)
      (norm_nonneg _) (by positivity)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ ha) (by positivity)

/-- Split the integral into the trivial range [1,L] and the range [L,N]
on which the uniform estimate D is available. -/
theorem damped_error_bound (χ : DirichletCharacter ℂ M) {H L D : ℝ} (η : ℝ)
    {N : ℕ} (hH : 0 < H) (hL : 1 ≤ L) (hLN : L ≤ N) (hlog : 1 ≤ log N)
    (hD : ∀ x : ℝ, L ≤ x → x ≤ N → ‖rawPartial χ η x - rawIntegral χ η x‖ ≤ D) :
    ‖damped N H η χ - (if χ = 1 then dampedIntegral H η N else 0)‖ ≤
      (1 + N / H) * D + 3 * L ^ 2 * log N / H := by
  have hN := hL.trans hLN
  have h₀ : 0 ≤ L := zero_le_one.trans hL
  have h₁ := norm_abelError_interval χ η hH zero_le_one hL
    (fun _ hx h => rawError_small χ η hx h hLN hlog)
  have h₂ := norm_abelError_interval χ η hH h₀ hLN hD
  have h₃ : ‖damping H η N * (rawPartial χ η N - rawIntegral χ η N)‖ ≤ D := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (damping_le_one hH η (h₀.trans hLN))).trans
      (hD _ hLN le_rfl)
  rw [damped_error_identity χ H η hN, ← intervalIntegral.integral_add_adjacent_intervals
    (abelError_intervalIntegrable χ H η zero_le_one hL)
    (abelError_intervalIntegrable χ H η h₀ hLN)]
  apply (norm_sub_le _ _).trans
  apply (add_le_add h₃ ((norm_add_le _ _).trans (add_le_add h₁ h₂))).trans
  exact le_of_eq (by ring)

end Intersective.Shifted
