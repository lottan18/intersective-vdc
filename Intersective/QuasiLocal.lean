import Intersective.CompleteProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Section 5. Local estimates for the quasipolynomial upper bound

The analytic input is the Chen–Nechaev estimate for each of the reduced
complete sums. We keep its constant C explicit. The cutoff J may be zero.
-/

noncomputable section
open Finset Real
namespace Intersective

/-- The distance from 1 to the line through 0 and z is |sin(arg z)|.
The difference of squared distances is the square of the distance along
that line to the perpendicular foot. -/
theorem disk_sine (z : ℂ) : |sin z.arg| ≤ ‖z - 1‖ := by
  have h : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2 * z.re + 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, h, ← Complex.norm_mul_cos_arg]
  nlinarith [sq_nonneg (‖z‖ - cos z.arg), sin_sq_add_cos_sq z.arg]

private theorem disk_angle {z : ℂ} {r : ℝ} (hz : ‖z - 1‖ ≤ r) (hr : r ≤ 1) :
    |z.arg| ≤ π / 2 := by
  apply Complex.abs_arg_le_pi_div_two_iff.mpr
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hz.trans hr))).1
  simp only [Complex.sub_re, Complex.one_re] at h
  linarith

/-- Sharp angular estimate from the tangent to the disk. -/
theorem arg_disk_arcsin {z : ℂ} {r : ℝ} (hz : ‖z - 1‖ ≤ r) (hr : r ≤ 1) :
    |z.arg| ≤ arcsin r := by
  have ha := disk_angle hz hr
  have hs : sin |z.arg| ≤ r := by
    rcases le_total 0 z.arg with h|h
    · rw [abs_of_nonneg h]
      exact (le_abs_self _).trans ((disk_sine z).trans hz)
    · rw [abs_of_nonpos h, Real.sin_neg]
      exact (neg_le_abs _).trans ((disk_sine z).trans hz)
  have h := arcsin_le_arcsin hs
  rwa [arcsin_sin (by linarith [abs_nonneg z.arg, Real.pi_pos]) ha] at h

theorem arg_disk_bound {z : ℂ} {r : ℝ} (hz : ‖z - 1‖ ≤ r) (hr : r ≤ 1/2) :
    |z.arg| ≤ 2 * r := by
  have ha := disk_angle hz (by linarith)
  have hs := (mul_abs_le_abs_sin ha).trans ((disk_sine z).trans hz)
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hs
  linarith [mul_le_mul_of_nonneg_left Real.pi_le_four ((norm_nonneg _).trans hz)]

/-- The complete-sum bound is stated after extracting p^t_j. -/
structure QuasiLocal (k C : ℝ) (p m J : ℕ) (S : ℕ → ℂ) : Prop where
  hk : 2 ≤ k
  hC : 0 ≤ C
  prime : p.Prime
  chen : ∃ t : ℕ → ℕ, (∀ j < J, t j < m) ∧ (∀ j < J, t j + 1 ≤ t (j + 1)) ∧
    ∀ j < J, ‖S j‖ ≤ C * (p : ℝ) ^ (t j) * (p : ℝ) ^ (((m : ℝ) - t j) * (1 - 1/k))
  stable : ∀ j, J ≤ j → S j = (p : ℂ)^m

def quasiA (k C : ℝ) : ℝ := C / (1 - (2 : ℝ) ^ (-(3 / (4*k))))

theorem quasiA_nonneg {k C : ℝ} (hk : 2 ≤ k) (hC : 0 ≤ C) : 0 ≤ quasiA k C := by
  have hk0 : 0 < k := by linarith
  exact div_nonneg hC (sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact neg_nonpos.mpr (by positivity))))

/-- The exact finite difference sum defining the untruncated prime factor. -/
def quasiStar (p J : ℕ) (S : ℕ → ℂ) (σ : ℝ) : ℂ :=
  ∑ j ∈ range (J+1), (((p : ℝ) ^ (-σ * j) : ℝ) : ℂ) * CompleteProduct.diff S j

private theorem t_gap {t : ℕ → ℕ} {m J : ℕ} (ht : ∀ j < J, t j < m)
    (hstep : ∀ j < J, t j + 1 ≤ t (j + 1)) {j : ℕ} (hj : j < J) : t j + (J-j) ≤ m := by
  induction J generalizing m with
  | zero => omega
  | succ n ih =>
    have hlast := ht n (Nat.lt_succ_self _)
    by_cases he : j = n
    · subst j
      omega
    have hall : ∀ i < n, t i < t n := by
      intro i hi
      have hm : ∀ l ≤ n, i < l → t i < t l := by
        intro l
        induction l with
        | zero => omega
        | succ l il =>
          intro hl hil
          have hs := hstep l (by omega)
          rcases lt_or_eq_of_le (show i ≤ l by omega) with h|h
          · have := il (by omega) h
            omega
          · subst i
            omega
      exact hm n le_rfl hi
    have := ih hall (fun i hi => hstep i (by omega)) (by omega)
    omega

private theorem sum_geometric {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (J : ℕ) :
    ∑ j ∈ range J, a^(J-j) ≤ a / (1-b) := by
  have hden : 0 < 1-b := by linarith
  induction J with
  | zero => simpa using div_nonneg ha hden.le
  | succ J ih =>
    rw [sum_range_succ, Nat.add_sub_cancel_left, pow_one]
    have he (j : ℕ) (hj : j ∈ range J) : a ^ (J+1-j) = a * a ^ (J-j) := by
      rw [mem_range] at hj
      rw [show J+1-j = (J-j)+1 by omega, pow_succ']
    rw [sum_congr rfl he, ← mul_sum]
    refine le_trans (add_le_add_left (mul_le_mul hab ih (sum_nonneg fun _ _ => by positivity)
      (ha.trans hab)) _) ?_
    field_simp
    exact le_of_eq (by ring)

namespace QuasiLocal

variable {k C : ℝ} {p m J : ℕ} {S : ℕ → ℂ} (h : QuasiLocal k C p m J S)
include h

lemma p_two : (2 : ℝ) ≤ p := by exact_mod_cast h.prime.two_le
lemma p_pos : (0 : ℝ) < p := by exact_mod_cast h.prime.pos
lemma p_one : (1 : ℝ) ≤ p := by exact_mod_cast h.prime.one_le
lemma k_pos : 0 < k := by linarith [h.hk]

/-- The local estimate after using m - t_j ≥ J - j. -/
theorem geometric_term (σ : ℝ) {j : ℕ} (hj : j < J) :
    (p : ℝ) ^ (((J : ℝ) - j) * σ) * ‖S j‖ ≤
      C * (p : ℝ)^m * ((p : ℝ) ^ (σ - 1/k))^(J-j) := by
  obtain ⟨t,ht,hstep,hCN⟩ := h.chen
  have hp := h.p_pos
  have hk := h.k_pos
  have hgap : (t j : ℝ) + ((J : ℝ) - j) ≤ m := by
    have h' : (↑(t j + (J-j)) : ℝ) ≤ m := Nat.cast_le.mpr (t_gap ht hstep hj)
    simpa only [Nat.cast_add, Nat.cast_sub hj.le] using h'
  refine (mul_le_mul_of_nonneg_left (hCN j hj) (by positivity :
    0 ≤ (p : ℝ) ^ (((J : ℝ) - j) * σ))).trans ?_
  rw [← Real.rpow_mul_natCast hp.le, Nat.cast_sub hj.le,
    ← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_natCast (p : ℝ) (t j),
    mul_assoc C, ← Real.rpow_add hp, mul_left_comm _ C, ← Real.rpow_add hp,
    mul_assoc C, ← Real.rpow_add hp]
  apply mul_le_mul_of_nonneg_left _ h.hC
  apply Real.rpow_le_rpow_of_exponent_le h.p_one
  field_simp
  linarith

/-- A uniform majorant for the geometric series, including J = 0. -/
theorem geometric {σ : ℝ} (hu : σ ≤ 1/(4*k)) :
    ∑ j ∈ range J, (p : ℝ) ^ (((J : ℝ) - j) * σ) * ‖S j‖ ≤
      quasiA k C * (p : ℝ)^m * (p : ℝ) ^ (σ - 1/k) := by
  have hk := h.k_pos
  have hC := h.hC
  let a := (p : ℝ) ^ (σ - 1/k)
  let b := (2 : ℝ) ^ (-(3/(4*k)))
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_neg_of_pos (by positivity))
  have hab : a ≤ b := by
    refine (Real.rpow_le_rpow_of_exponent_le h.p_one
      (show σ - 1/k ≤ -(3/(4*k)) by
        have hx : 1/(4*k) - 1/k = -(3/(4*k)) := by field_simp; ring
        linarith)).trans ?_
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) h.p_two (neg_nonpos.mpr (by positivity))
  refine (sum_le_sum fun j hj => h.geometric_term σ (mem_range.mp hj)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_geometric ha hab hb J)
    (by positivity : 0 ≤ C * (p : ℝ)^m)).trans ?_
  unfold quasiA a b
  exact le_of_eq (by ring)

/-- Summation by parts, using S_J = p^m. -/
theorem star (σ : ℝ) :
    quasiStar p J S σ =
      (((p : ℝ)^((m : ℝ) - σ * J) : ℝ) : ℂ) +
      (1 - (((p : ℝ)^(-σ) : ℝ) : ℂ)) *
        ∑ j ∈ range J, (((p : ℝ)^(-σ * j) : ℝ) : ℂ) * S j := by
  have hp := h.p_pos
  let b (j : ℕ) : ℂ := (((p : ℝ)^(-σ * j) : ℝ) : ℂ)
  have hs (j : ℕ) : b (j+1) = (((p : ℝ)^(-σ) : ℝ) : ℂ) * b j := by
    unfold b
    rw [← Complex.ofReal_mul, ← Real.rpow_add hp, Nat.cast_add, Nat.cast_one]
    congr 2
    ring
  have ht : b J * S J = (((p : ℝ)^((m : ℝ) - σ * J) : ℝ) : ℂ) := by
    rw [h.stable J le_rfl, ← Complex.ofReal_natCast, ← Complex.ofReal_pow]
    unfold b
    rw [← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_add hp]
    congr 2
    ring
  have hsum : quasiStar p J S σ =
      (∑ j ∈ range (J+1), b j * S j) - ∑ j ∈ range J, b (j+1) * S j := by
    change (∑ j ∈ range (J+1), b j * CompleteProduct.diff S j) = _
    rw [sum_range_succ', sum_range_succ']
    simp only [CompleteProduct.diff, mul_sub, sum_sub_distrib]
    ring
  rw [hsum, sum_range_succ, ht]
  simp_rw [hs, mul_assoc, ← mul_sum]
  ring

/-- Divide the local factor by its positive main term. -/
theorem star_relative (σ : ℝ) :
    quasiStar p J S σ / (((p : ℝ)^((m : ℝ) - σ * J) : ℝ) : ℂ) - 1 =
      (((1 - (p : ℝ)^(-σ)) / (p : ℝ)^m : ℝ) : ℂ) *
        ∑ j ∈ range J, (((p : ℝ)^(((J : ℝ) - j) * σ) : ℝ) : ℂ) * S j := by
  have hp := h.p_pos
  have ht : (((p : ℝ)^((m : ℝ) - σ * J) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp _).ne'
  rw [h.star, add_div, div_self ht, add_sub_cancel_left, mul_sum, sum_div, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : (p : ℝ)^(-σ * j) / (p : ℝ)^((m : ℝ) - σ * J) =
      (p : ℝ)^(((J : ℝ) - j) * σ) / (p : ℝ)^m := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hp, ← Real.rpow_sub hp]
    congr 1
    ring
  have hh := congrArg Complex.ofReal he
  simp only [Complex.ofReal_div] at hh
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  calc
    _ = (1 - (((p : ℝ)^(-σ) : ℝ) : ℂ)) *
          ((((p : ℝ)^(-σ * j) : ℝ) : ℂ) / (((p : ℝ)^((m : ℝ) - σ * J) : ℝ) : ℂ)) *
          S j := by ring
    _ = _ := by rw [hh]; ring

/-- Relative error before the elementary estimate 1 - p^(-σ) ≤ σ log p. -/
theorem relative_factor {σ : ℝ} (hσ : 0 ≤ σ) (hu : σ ≤ 1/(4*k)) :
    ‖quasiStar p J S σ / (((p : ℝ)^((m : ℝ) - σ * J) : ℝ) : ℂ) - 1‖ ≤
      (1 - (p : ℝ)^(-σ)) * quasiA k C * (p : ℝ)^(σ - 1/k) := by
  have hp := h.p_pos
  have he : 0 ≤ 1 - (p : ℝ)^(-σ) :=
    sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos h.p_one (neg_nonpos.mpr hσ))
  rw [h.star_relative, norm_mul, Complex.norm_real, norm_of_nonneg (by positivity)]
  have hs := norm_sum_le (range J)
    (fun j => (((p : ℝ)^(((J : ℝ) - j) * σ) : ℝ) : ℂ) * S j)
  simp only [norm_mul, Complex.norm_real, norm_of_nonneg (Real.rpow_nonneg hp.le _)] at hs
  refine (mul_le_mul_of_nonneg_left (hs.trans (h.geometric hu))
    (by positivity : 0 ≤ (1 - (p : ℝ)^(-σ)) / (p : ℝ)^m)).trans ?_
  exact le_of_eq (by field_simp)

/-- The relative error estimate (5.5). -/
theorem relative {σ : ℝ} (hσ : 0 ≤ σ) (hu : σ ≤ 1/(4*k)) :
    ‖quasiStar p J S σ / (((p : ℝ)^((m : ℝ) - σ * J) : ℝ) : ℂ) - 1‖ ≤
      quasiA k C * σ * log p * (p : ℝ)^(σ - 1/k) := by
  have hp := h.p_pos
  have ha := quasiA_nonneg h.hk h.hC
  have he : 1 - (p : ℝ)^(-σ) ≤ σ * log p := by
    rw [Real.rpow_def_of_pos hp]
    linarith [Real.add_one_le_exp (log p * -σ)]
  refine (h.relative_factor hσ hu).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_assoc (quasiA k C), mul_comm (quasiA k C)]
  exact mul_le_mul_of_nonneg_right he ha

/-- Uniform bound on the logarithmic factor for all primes. -/
theorem log_factor {σ : ℝ} (hu : σ ≤ 1/(4*k)) :
    log p * (p : ℝ)^(σ - 1/k) ≤ 4*k := by
  have hk := h.k_pos
  have hp := h.p_pos
  have ha : σ - 1/k ≤ -(1/(4*k)) := by
    have he : 1/k = 4 * (1/(4*k)) := by field_simp
    linarith [show 0 ≤ 1/(4*k) by positivity]
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h.p_one ha)
    (log_nonneg h.p_one)).trans ?_
  rw [rpow_neg hp.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have he := log_le_sub_one_of_pos (rpow_pos_of_pos hp (1/(4*k)))
  rw [log_rpow hp, one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at he
  rw [one_div]
  linarith

/-- The local factor lies in the disk used for the argument estimate. -/
theorem radius_le {σ : ℝ} (hσ : 0 ≤ σ) (hu : σ ≤ 1/(4*k))
    (hsmall : quasiA k C * σ * (4*k) ≤ 1/2) :
    quasiA k C * σ * log p * (p : ℝ)^(σ - 1/k) ≤ 1/2 := by
  rw [mul_assoc (quasiA k C * σ)]
  exact (mul_le_mul_of_nonneg_left (h.log_factor hu)
    (mul_nonneg (quasiA_nonneg h.hk h.hC) hσ)).trans hsmall

/-- The local argument bound. Positive scaling preserves the argument. -/
theorem angle {σ : ℝ} (hσ : 0 ≤ σ) (hu : σ ≤ 1/(4*k))
    (hsmall : quasiA k C * σ * (4*k) ≤ 1/2) :
    |(quasiStar p J S σ).arg| ≤
      2 * (quasiA k C * σ * log p * (p : ℝ)^(σ - 1/k)) := by
  have hp := h.p_pos
  have harg := arg_disk_bound (h.relative hσ hu) (h.radius_le hσ hu hsmall)
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.arg_mul_ofReal _ (by positivity)] at harg
  exact harg


/-- Beyond the stabilization point, adding a term changes neither the
complete sum nor the error majorant. -/
theorem diff_zero {j : ℕ} (hj : J < j) : CompleteProduct.diff S j = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    rw [CompleteProduct.diff, h.stable _ hj.le, h.stable j (by omega), sub_self]

omit h in
private theorem variation_triangle (S : ℕ → ℂ) (J : ℕ) :
    ∑ j ∈ range (J+1), ‖CompleteProduct.diff S j‖ ≤
      ‖S J‖ + 2 * ∑ j ∈ range J, ‖S j‖ := by
  induction J with
  | zero => simp [CompleteProduct.diff]
  | succ J ih =>
    rw [sum_range_succ, sum_range_succ (f := fun j => ‖S j‖), CompleteProduct.diff]
    linarith [norm_sub_le (S (J+1)) (S J)]

/-- The total variation bound follows from the geometric estimate at σ = 0. -/
theorem variation :
    ∑ j ∈ range (J+1), ‖CompleteProduct.diff S j‖ ≤
      (p : ℝ)^m * (1 + 2 * quasiA k C * (p : ℝ)^(-(1/k))) := by
  have hk := h.k_pos
  have hs := h.geometric (σ := 0) (by positivity)
  simp only [mul_zero, rpow_zero, one_mul, zero_sub] at hs
  refine (variation_triangle S J).trans ?_
  rw [h.stable J le_rfl, norm_pow, Complex.norm_natCast]
  linarith

end QuasiLocal

namespace QuasiLocal
section FiniteCutoff

variable {ι : Type*} (P : ι → ℕ) (T : ι → ℕ → ℂ) (i : ι)
  {k C : ℝ} {m J K : ℕ} (h : QuasiLocal k C (P i) m J (T i)) (hJ : J ≤ K)
include h hJ

/-- Identify the factor from Section 4 with the complete sum in Section 5.
The common truncation index K can exceed the local cutoff J. -/
theorem localTerm_sum (σ : ℝ) :
    (∑ j : Fin (K+1), CompleteProduct.localTerm P T (fun d => (d : ℝ)^(-σ)) K i j) =
      quasiStar (P i) J (T i) σ := by
  unfold CompleteProduct.localTerm quasiStar
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    ((((P i ^ j : ℕ) : ℝ)^(-σ) : ℝ) : ℂ) * CompleteProduct.diff (T i) j)]
  have he (j : ℕ) : ((P i ^ j : ℕ) : ℝ)^(-σ) = (P i : ℝ)^(-σ * j) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul h.p_pos.le, mul_comm]
  simp only [he]
  exact (sum_subset (range_mono (Nat.succ_le_succ hJ)) fun j _ hj =>
    by rw [h.diff_zero (by rw [mem_range] at hj; omega), mul_zero]).symm

/-- Since b_d = d^(-σ), all weights in E_σ cancel. -/
theorem localError_eq (σ : ℝ) :
    CompleteProduct.localError P T (fun d => (d : ℝ)^(-σ)) K σ i =
      ∑ j ∈ range (J+1), ‖CompleteProduct.diff (T i) j‖ := by
  unfold CompleteProduct.localError
  have he (j : ℕ) : (P i : ℝ)^((j : ℝ) * σ) * ((P i ^ j : ℕ) : ℝ)^(-σ) = 1 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul h.p_pos.le, mul_neg, ← Real.rpow_add h.p_pos,
      add_neg_cancel, Real.rpow_zero]
  simp only [he, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => ‖CompleteProduct.diff (T i) j‖)]
  exact (sum_subset (range_mono (Nat.succ_le_succ hJ)) fun j _ hj =>
    by rw [h.diff_zero (by rw [mem_range] at hj; omega), norm_zero]).symm

theorem localError (σ : ℝ) :
    CompleteProduct.localError P T (fun d => (d : ℝ)^(-σ)) K σ i ≤
      (P i : ℝ)^m * (1 + 2 * quasiA k C * (P i : ℝ)^(-(1/k))) := by
  rw [localError_eq P T i h hJ]
  exact h.variation

end FiniteCutoff
end QuasiLocal
end Intersective
