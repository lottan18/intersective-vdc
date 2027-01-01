import Intersective.QuasiMajorVariation
import Intersective.QuasiMinorPartial
import Mathlib.Data.Int.CardIntervalMod

/-!
# Partial summation on one residue class

First replace the polynomial by its leading monomial. The weighted counting
function of each residue class modulo M is t + O(M), uniformly in t.
Abel summation against the smoothed phase therefore gives the ordinary
integral, with the error controlled by the integral of the absolute
derivative. The lower cutoff and the lower coefficients contribute to
the same error term.
-/

noncomputable section
open Polynomial MeasureTheory Finset

namespace Intersective.QuasiMajor
namespace Abel

def coeff (i M n : ℕ) : ℂ := if 1 ≤ n ∧ n % M = i then (M:ℂ) else 0

theorem sum_coeff (i M X : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Icc 0 X, f n * coeff i M n =
      (M:ℂ) * ∑ n ∈ Icc 1 X with n % M = i, f n := by
  have he : {n ∈ Icc 0 X | 1 ≤ n ∧ n % M = i} =
      {n ∈ Icc 1 X | n % M = i} := by ext; simp [and_left_comm, and_assoc]
  simp only [coeff, mul_ite, mul_zero, ← sum_filter, he, Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem card {i M : ℕ} (hi : i < M) (X : ℕ) :
    #{n ∈ Icc 1 X | n % M = i} =
      X / M + if (i + M - 1) % M < X % M then 1 else 0 := by
  have hm : 0 < M := by omega
  rw [← Nat.count_modEq_card X hm, Nat.count_eq_card_filter_range]
  have hiff (n : ℕ) : (n+1) % M = i ↔ n ≡ i + M - 1 [MOD M] := by
    have hmod : (i+M-1+1) % M = i := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i+M), Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    constructor
    · intro hn
      exact Nat.ModEq.add_right_cancel' 1 (hn.trans hmod.symm)
    · intro hn
      exact (show (n+1)%M = _ from hn.add_right 1).trans hmod
  symm
  refine card_bij' (fun n _ => n+1) (fun n _ => n-1) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, mem_range.mp hn₁⟩, (hiff n).mpr hn₂⟩
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp hn₁
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (hiff _).mp (by rw [Nat.sub_add_cancel ha]; exact hn₂)⟩
  · intro n _
    exact Nat.add_sub_cancel _ _
  · intro n hn
    exact Nat.sub_add_cancel (mem_Icc.mp (mem_filter.mp hn).1).1

theorem discrepancy {i M : ℕ} (hi : i < M) {t : ℝ} (ht : 0 ≤ t) :
    ‖(∑ n ∈ Icc 0 ⌊t⌋₊, coeff i M n) - (t:ℂ)‖ ≤ M := by
  have hc := sum_coeff i M ⌊t⌋₊ (fun _ => 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, card hi] at hc
  let X := ⌊t⌋₊
  have hm := Nat.mod_lt X (show M > 0 by omega)
  have hu := Nat.mod_add_div X M
  have hl : (X:ℝ) ≤ t := Nat.floor_le ht
  have ht' : t < (X:ℝ) + 1 := Nat.lt_floor_add_one t
  have hm' : (X:ℝ) + 1 ≤ M + (M:ℝ) * (X/M:ℕ) := by exact_mod_cast (by omega :
    X + 1 ≤ M + M * (X/M))
  have hu' : (M:ℝ) * (X/M:ℕ) ≤ X := by exact_mod_cast Nat.mul_div_le X M
  rw [hc, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  change |(M:ℝ) * ((X / M + if (i + M - 1) % M < X % M then 1 else 0 : ℕ) : ℝ) - t| ≤ M
  split <;> push_cast <;> apply abs_le.mpr <;> constructor <;>
    linarith [show 0 ≤ (M:ℝ) by positivity]


/-- Subtract integration by parts from Abel's identity for a progression. -/
theorem formula {i M : ℕ} {X : ℕ} {f f' : ℝ → ℂ}
    (df : ∀ t, HasDerivAt f (f' t) t) (cf' : Continuous f') :
    (M:ℂ) * (∑ n ∈ Icc 1 X with n % M = i, f n) - (∫ t in (0:ℝ)..X, f t) =
      f X * ((∑ n ∈ Icc 0 X, coeff i M n) - (X:ℂ)) -
        ∫ t in Set.Ioc (0:ℝ) X, f' t * ((∑ n ∈ Icc 0 ⌊t⌋₊, coeff i M n) - (t:ℂ)) := by
  have hX := Nat.cast_nonneg (α := ℝ) X
  have hderiv : deriv f = f' := funext fun t => (df t).deriv
  have hi : IntegrableOn (deriv f) (Set.Icc 0 X) volume := by
    rw [hderiv]
    exact cf'.integrableOn_Icc
  have h₁ := sum_mul_eq_sub_integral_mul (coeff i M) hX
    (fun t _ => (df t).differentiableAt) hi
  simp only [hderiv, Nat.floor_natCast] at h₁
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := (X:ℝ)) (u := f) (u' := f') (v := Complex.ofReal)
    (v' := fun _ => 1) (fun t _ => df t) (fun t _ => by
      simpa using (hasDerivAt_id' t).ofReal_comp)
    (cf'.intervalIntegrable _ _) intervalIntegrable_const
  simp only [mul_one, Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_natCast] at h₂
  rw [intervalIntegral.integral_of_le hX] at h₂
  rw [← sum_coeff i M X (fun n => f n), h₁, intervalIntegral.integral_of_le hX,
    h₂]
  have hi₁ := (integrableOn_mul_sum_Icc (coeff i M) (m := 0)
    (le_refl (0:ℝ)) (cf'.integrableOn_Icc (b := (X:ℝ)))).mono_set Set.Ioc_subset_Icc_self
  have hi₂ : IntegrableOn (fun t => f' t * (t:ℂ)) (Set.Ioc (0:ℝ) X) volume :=
    (cf'.mul Complex.continuous_ofReal).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_of_le hX, integral_sub hi₁ hi₂]
  ring

/-- The derivative bound is integrated using its explicit antiderivative G. -/
theorem estimate {i M : ℕ} (hi : i < M) (X : ℕ) {f f' : ℝ → ℂ} {G G' : ℝ → ℝ}
    (df : ∀ t, HasDerivAt f (f' t) t) (cf' : Continuous f')
    (dG : ∀ t, HasDerivAt G (G' t) t) (cG' : Continuous G')
    (hf : ‖f X‖ ≤ 1) (hvar : ∀ t ≥ 0, ‖f' t‖ ≤ G' t) :
    ‖(M:ℂ) * (∑ n ∈ Icc 1 X with n % M = i, f n) - ∫ t in (0:ℝ)..X, f t‖ ≤
      (M:ℝ) * (1 + (G X - G 0)) := by
  have hX := Nat.cast_nonneg (α := ℝ) X
  have h₁ := discrepancy hi hX
  rw [Nat.floor_natCast, Complex.ofReal_natCast] at h₁
  have h₂ : IntegrableOn (fun t => G' t * (M:ℝ)) (Set.Ioc (0:ℝ) X) volume :=
    (cG'.mul continuous_const).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [formula df cf']
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (mul_le_mul hf h₁ (norm_nonneg _) zero_le_one)
    (norm_integral_le_of_norm_le h₂ ?_)).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht₀ := ht.1.le
    rw [norm_mul]
    exact mul_le_mul (hvar t ht₀) (discrepancy hi ht₀) (norm_nonneg _)
      ((norm_nonneg _).trans (hvar t ht₀))
  · rw [integral_mul_const, ← intervalIntegral.integral_of_le hX,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dG t)
        (cG'.intervalIntegrable _ _)]
    ring


open QuasiMinor (slope slope_nonpos smooth_deriv)

/-- Derivative of the leading term of the phase. -/
def speed (h : ℤ[X]) (η t : ℝ) : ℝ :=
  2 * Real.pi * (η * h.leadingCoeff * (h.natDegree * t^(h.natDegree-1)))

def kernelDeriv (h : ℤ[X]) (H η t : ℝ) : ℂ :=
  (slope h.natDegree H t : ℂ) *
    quasiPhase (η * h.leadingCoeff * t^h.natDegree) +
  (quasiSmooth h.natDegree H t : ℂ) *
    (quasiPhase (η * h.leadingCoeff * t^h.natDegree) * (↑(speed h η t) * Complex.I))

def controlDeriv (h : ℤ[X]) (H η t : ℝ) : ℝ :=
  top h * |η| * (h.natDegree * t^(h.natDegree - 1)) - slope h.natDegree H t

theorem kernel_deriv (h : ℤ[X]) (H η t : ℝ) :
    HasDerivAt (quasiKernel h H η) (kernelDeriv h H η t) t := by
  have hp := ((hasDerivAt_id' t).pow h.natDegree).const_mul (η * (h.leadingCoeff : ℝ))
  have he := ((hp.const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I).cexp
  simpa only [quasiKernel, kernelDeriv, quasiPhase, speed, Pi.pow_apply, mul_one] using!
    ((smooth_deriv h.natDegree H t).ofReal_comp.mul he)

theorem control_deriv (h : ℤ[X]) (H η t : ℝ) :
    HasDerivAt (control h H η) (controlDeriv h H η t) t := by
  have hp := ((hasDerivAt_id' t).pow h.natDegree).const_mul (top h * |η|)
  simpa only [control, controlDeriv, Pi.pow_apply, mul_one] using!
    hp.sub (smooth_deriv h.natDegree H t)

theorem deriv_le (h : ℤ[X]) {H : ℝ} (hH : 0 < H) (η t : ℝ) (ht : 0 ≤ t) :
    ‖kernelDeriv h H η t‖ ≤ controlDeriv h H η t := by
  unfold kernelDeriv controlDeriv
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_quasiPhase, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (slope_nonpos _ hH ht), abs_of_pos (quasiSmooth_pos _ _ _),
    Complex.norm_I, one_mul, mul_one]
  have he : |speed h η t| = top h * |η| * (h.natDegree * t^(h.natDegree-1)) := by
    unfold speed top
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ h.natDegree * t^(h.natDegree - 1))]
    ring
  have hw := mul_le_of_le_one_left (abs_nonneg (speed h η t))
    (quasiSmooth_le_one (k := h.natDegree) hH ht)
  linarith


theorem kernel_estimate (h : ℤ[X]) {i M : ℕ} (hi : i < M) (X : ℕ)
    {H : ℝ} (hH : 0 < H) (η : ℝ) :
    ‖(M:ℂ) * (∑ n ∈ Icc 1 X with n % M = i, quasiKernel h H η n) -
      ∫ t in (0:ℝ)..X, quasiKernel h H η t‖ ≤
      (M:ℝ) * (1 + (control h H η X - control h H η 0)) := by
  apply estimate hi X (kernel_deriv h H η) _ (control_deriv h H η) _ _ (deriv_le h hH η)
  · unfold kernelDeriv speed quasiPhase QuasiMinor.slope quasiSmooth
    fun_prop
  · unfold controlDeriv QuasiMinor.slope quasiSmooth
    fun_prop
  · rw [norm_quasiKernel]
    exact quasiSmooth_le_one hH (Nat.cast_nonneg _)

theorem trim (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (i M n₀ X : ℕ) :
    ‖(∑ n ∈ Icc 0 X with n % M = i, f n) -
      ∑ n ∈ Icc n₀ X with n % M = i, f n‖ ≤ n₀ := by
  let S := {n ∈ Icc 0 X | n % M = i}
  let T := {n ∈ Icc n₀ X | n % M = i}
  have hTS : T ⊆ S := by
    intro n hn
    simp [S,T] at *
    exact ⟨hn.1.2, hn.2⟩
  have sub : S \ T ⊆ range n₀ := by
    intro n hn
    simp [S,T] at hn
    exact mem_range.mpr (by omega)
  rw [← sum_sdiff_eq_sub hTS]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ => hf n)).trans ?_)
  simpa using (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans (card_range n₀).le)

theorem replace_phase (h : ℤ[X]) (i M n₀ : ℕ) {X : ℕ} (hX : 0 < X)
    {H : ℝ} (hH : 0 < H) (η : ℝ) :
    ‖sampled h i M n₀ X H η -
      (M:ℂ) * ∑ n ∈ Icc 1 X with n % M = i, quasiKernel h H η n‖ ≤
      (M:ℝ) * (n₀ + 1 + (X:ℝ) * (lower h * |η| * (X:ℝ)^(h.natDegree-1))) := by
  have hs (n : ℕ) : ‖sample h H η n‖ ≤ 1 := by
    rw [sample, norm_mul, norm_quasiPhase, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (quasiSmooth_pos _ _ _)]
    exact quasiSmooth_le_one hH (Nat.cast_nonneg _)
  rw [sampled, ← mul_sub, norm_mul, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ n ∈ Icc 1 X with n % M = i, sample h H η n) _).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le_norm_sub_add_norm_sub _
      (∑ n ∈ Icc 0 X with n % M = i, sample h H η n) _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev]
      exact trim _ hs i M n₀ X
    · simpa using trim _ hs i M 1 X
  · rw [← sum_sub_distrib]
    let D := lower h * |η| * (X:ℝ)^(h.natDegree-1)
    have hD : 0 ≤ D := by unfold D; have := lower_nonneg h; positivity
    refine (norm_sum_le _ _).trans (le_trans (b :=
      ∑ n ∈ Icc 1 X with n % M = i, D) ?_ ?_)
    · refine sum_le_sum fun n hn => ?_
      rw [sample, quasiKernel, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (quasiSmooth_pos _ _ _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (quasiSmooth_le_one hH
        (Nat.cast_nonneg n))).trans ?_
      exact phase_error h hX (mem_Icc.mp (mem_filter.mp hn).1).2 η
    · rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hD
      refine (card_filter_le _ _).trans ?_
      simp

end Abel

/-- The finite-interval major arc estimate on a single residue class,
obtained by Abel summation. -/
theorem sampled_finite_abel (h : ℤ[X]) (hk : 2 ≤ h.natDegree)
    {i M : ℕ} (hi : i < M) (n₀ : ℕ) {X : ℕ} (hX : 0 < X)
    {H : ℝ} (hH : 0 < H) (η : ℝ) :
    ‖sampled h i M n₀ X H η - ∫ t in (0:ℝ)..X, quasiKernel h H η t‖ ≤
      abelConstant h n₀ * (M * (1 + |η| * (X:ℝ)^h.natDegree)) := by
  have hlo := lower_nonneg h
  have htop := top_nonneg h
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
    (Abel.replace_phase h i M n₀ hX hH η) (Abel.kernel_estimate h hi X hH η)).trans ?_)
  have hc : control h H η X - control h H η 0 ≤ top h * |η| * (X:ℝ)^h.natDegree + 1 := by
    unfold control
    linarith [quasiSmooth_pos h.natDegree H X,
      quasiSmooth_le_one (k := h.natDegree) hH (le_refl (0 : ℝ)),
      show 0 ≤ top h * |η| * (0:ℝ)^h.natDegree by positivity]
  have he : (X:ℝ) * (lower h * |η| * (X:ℝ)^(h.natDegree-1)) =
      lower h * (|η| * (X:ℝ)^h.natDegree) := by
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h.natDegree)]
    ring
  rw [he]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hc) (Nat.cast_nonneg M))).trans ?_
  unfold abelConstant
  have ht : 0 ≤ (M:ℝ) * (top h + lower h) := by positivity
  have hu : 0 ≤ (M:ℝ) * ((n₀:ℝ)+3) * (|η| * (X:ℝ)^h.natDegree) := by positivity
  linarith

end Intersective.QuasiMajor
