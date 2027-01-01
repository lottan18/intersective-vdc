import Intersective.LocalWeights

/-! # Section 10. Local weights for bad primes

The set of admissible digits has no opposite pairs and is stable under
multiplication by nonzero Rth powers.  These are precisely the hypotheses
used from the bad-primes lemma in this calculation.
-/

set_option maxHeartbeats 800000
noncomputable section
open Finset Complex
namespace Intersective

/-- The odd sign function after rescaling by (Q/p)^j. -/
structure DigitSign (p R : ℕ) [Fact p.Prime] where
  φ : ZMod p → ℝ
  odd : ∀ u, φ (-u) = -φ u
  bound : ∀ u, |φ u| ≤ 1
  stable : ∀ b : ZMod p, b ≠ 0 → ∀ u, φ (b ^ R * u) = φ u

namespace DigitSign
variable {p R : ℕ} [Fact p.Prime]

/-- A digit v is placed at v/c, where the application takes c = (Q/p)^j. -/
def ofDigits (A : Set (ZMod p)) (c : ZMod p)
    (hA : ∀ v ∈ A, -v ∉ A)
    (hstable : ∀ b : ZMod p, b ≠ 0 → ∀ v, b ^ R * v ∈ A ↔ v ∈ A) :
    DigitSign p R := by
  classical
  refine ⟨fun u => if c * u ∈ A then 1 else if -(c * u) ∈ A then -1 else 0, ?_, ?_, ?_⟩
  · intro u
    by_cases hu : c * u ∈ A
    · simp [mul_neg, hu, hA _ hu]
    · by_cases hn : -(c * u) ∈ A <;> simp [mul_neg, hu, hn]
  · intro u
    split_ifs <;> norm_num
  · intro b hb u
    rw [mul_left_comm c (b ^ R), ← mul_neg, hstable b hb, hstable b hb]

theorem ofDigits_one (A : Set (ZMod p)) (c : ZMod p)
    (hA : ∀ v ∈ A, -v ∉ A)
    (hstable : ∀ b : ZMod p, b ≠ 0 → ∀ v, b ^ R * v ∈ A ↔ v ∈ A)
    {u : ZMod p} (hu : c * u ∈ A) : (ofDigits A c hA hstable).φ u = 1 := by
  classical
  simp [ofDigits, hu]

variable (D : DigitSign p R)

@[simp] theorem φ_zero : D.φ 0 = 0 := by
  have h := D.odd 0
  rw [neg_zero] at h
  linarith

/-- The transform in the weight correction. Oddness makes it real. -/
def T (a : ZMod p) : ℝ :=
  (I * ∑ u : ZMod p, (D.φ u : ℂ) * ZMod.stdAddChar (u * -a)).re

theorem coe_T (a : ZMod p) :
    (D.T a : ℂ) = I * ∑ u : ZMod p, (D.φ u : ℂ) * ZMod.stdAddChar (u * -a) := by
  apply Complex.conj_eq_iff_re.mp
  rw [map_mul (starRingEnd ℂ), Complex.conj_I, map_sum, neg_mul,
    ← mul_neg, ← sum_neg_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun u => ?_
  change _ = (D.φ (-u) : ℂ) * ZMod.stdAddChar (-u * -a)
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, D.odd, Complex.ofReal_neg, neg_mul,
    neg_mul, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

@[simp] theorem T_zero : D.T 0 = 0 := by
  simp [T, AddChar.map_zero_eq_one, Complex.mul_re, Complex.im_sum]

theorem T_stable (a b : ZMod p) (hb : b ≠ 0) : D.T (a * b ^ R) = D.T a := by
  apply Complex.ofReal_injective
  rw [D.coe_T, D.coe_T]
  congr 1
  let e := Equiv.mulLeft₀ (b ^ R) (pow_ne_zero _ hb)
  refine Fintype.sum_equiv e _ _ fun u => ?_
  change _ = (D.φ (b ^ R * u) : ℂ) * ZMod.stdAddChar (b ^ R * u * -a)
  rw [D.stable b hb, show u * -(a * b ^ R) = b ^ R * u * -a by ring]

private theorem T_dft (a : ZMod p) :
    (D.T a : ℂ) = I * ZMod.dft (fun u => (D.φ u : ℂ)) a := by
  rw [D.coe_T, ZMod.dft_apply]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [mul_neg, smul_eq_mul, mul_comm]

private theorem dft_T (u : ZMod p) :
    ZMod.dft (fun a => (D.T a : ℂ)) u = -I * (p : ℂ) * (D.φ u : ℂ) := by
  simp only [D.T_dft, ZMod.dft_const_mul, ZMod.dft_dft, smul_eq_mul, D.odd, Complex.ofReal_neg]
  ring

/-- Parseval's identity for T. We use symmetry of the transform matrix
and Fourier inversion, with oddness accounting for the minus sign. -/
theorem T_parseval :
    (∑ a : ZMod p, D.T a ^ 2) = (p : ℝ) * ∑ u : ZMod p, D.φ u ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ a : ZMod p, ∑ u : ZMod p, I * (D.φ u : ℂ) *
          (ZMod.stdAddChar (-(a * u)) * (D.T a : ℂ)) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sq]
      conv_lhs => arg 1; rw [D.T_dft, ZMod.dft_apply]
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun u _ => ?_
      rw [smul_eq_mul, mul_comm u a]
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [← mul_sum]
      change I * (D.φ u : ℂ) * ZMod.dft (fun a => (D.T a : ℂ)) u = _
      rw [D.dft_T]
      ring_nf
      simp [I_sq]

/-- Each nonzero element of the orbit has at most R preimages, by the
root bound applied to X^R - v/a. -/
theorem card_orbit (hR : 0 < R) (a : ZMod p) (ha : a ≠ 0) :
    p - 1 ≤ (((univ : Finset (ZMod p)).erase 0).image (fun b => a * b ^ R)).card * R := by
  let U := (univ : Finset (ZMod p)).erase 0
  have hu : U.card = p - 1 := by simp [U, ZMod.card]
  rw [← hu, Finset.card_eq_sum_card_image (fun b => a * b ^ R) U, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun v _ => ?_
  have hsub : {b ∈ U | a * b ^ R = v} ⊆ Polynomial.nthRootsFinset R (v / a) := by
    intro b hb
    rw [Polynomial.mem_nthRootsFinset hR, eq_div_iff ha, mul_comm]
    exact (mem_filter.mp hb).2
  refine (card_le_card hsub).trans ?_
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

/-- Parseval bounds the sum of squares on the entire orbit. -/
theorem T_bound (hR : 0 < R) (a : ZMod p) : |D.T a| ≤ Real.sqrt ((R : ℝ) * p) := by
  by_cases ha : a = 0
  · rw [ha, D.T_zero, abs_zero]; exact Real.sqrt_nonneg _
  let U := (univ : Finset (ZMod p)).erase 0
  let O := U.image (fun b => a * b ^ R)
  have hp := (Fact.out : p.Prime).one_lt
  have hcard : (p : ℝ) - 1 ≤ (O.card : ℝ) * R := by
    have h : p - 1 ≤ O.card * R := card_orbit hR a ha
    simpa only [Nat.cast_sub hp.le, Nat.cast_one, Nat.cast_mul] using
      Nat.cast_le (α := ℝ) |>.mpr h
  have hφ : (∑ u : ZMod p, D.φ u ^ 2) ≤ (p : ℝ) - 1 := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), D.φ_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero]
    have h := sum_le_card_nsmul U (fun u => D.φ u ^ 2) (1 : ℝ) (fun u _ => by
      simpa using (sq_le_sq.mpr (by simpa using D.bound u) : D.φ u ^ 2 ≤ (1 : ℝ) ^ 2))
    simpa [U, ZMod.card, Nat.cast_sub hp.le] using h
  have hO : (O.card : ℝ) * D.T a ^ 2 ≤ (p : ℝ) * (p - 1 : ℝ) := by
    calc
      _ = ∑ b ∈ O, D.T b ^ 2 := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
        rw [D.T_stable a v (mem_erase.mp hv).1]
      _ ≤ ∑ b : ZMod p, D.T b ^ 2 := sum_le_univ_sum_of_nonneg fun b => sq_nonneg _
      _ ≤ _ := by rw [D.T_parseval]; exact mul_le_mul_of_nonneg_left hφ (by positivity)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (by exact_mod_cast hp : (1 : ℝ) < p))
  calc
    _ ≤ ((O.card : ℝ) * R) * D.T a ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = (R : ℝ) * ((O.card : ℝ) * D.T a ^ 2) := by ring
    _ ≤ (R : ℝ) * ((p : ℝ) * (p - 1 : ℝ)) := mul_le_mul_of_nonneg_left hO (by positivity)
    _ = _ := by ring

/-- Prescribe the common real part on otherwise unconstrained nonzero frequencies. -/
def wtFourier (s t : ℝ) (u : ZMod p) : ℂ :=
  ((Real.exp (-s) * Real.cos t : ℝ) : ℂ) +
    (if u = 0 then 1 - ((Real.exp (-s) * Real.cos t : ℝ) : ℂ) else 0) -
    I * ((Real.exp (-s) * Real.sin t : ℝ) : ℂ) * (D.φ u : ℂ)

/-- The real weights obtained by inverting the preceding Fourier sum. -/
def wt (s t : ℝ) (a : ZMod p) : ℝ :=
  (if a = 0 then Real.exp (-s) * Real.cos t else 0) +
    (1 - Real.exp (-s) * Real.cos t) / p -
    Real.exp (-s) * Real.sin t / p * D.T a

theorem wt_real (s : ℝ) (a : ZMod p) :
    D.wt s 0 a = (if a = 0 then Real.exp (-s) else 0) + (1 - Real.exp (-s)) / p := by
  simp [wt]

theorem wt_inversion (s t : ℝ) (a : ZMod p) :
    ZMod.dft (D.wtFourier s t) a = (p : ℂ) * ↑(D.wt s t a) := by
  let x := Real.exp (-s) * Real.cos t
  let y := Real.exp (-s) * Real.sin t
  have hs : ∑ u : ZMod p, ZMod.stdAddChar (u * -a) = if a = 0 then (p : ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    simp only [neg_eq_zero, Nat.cast_ite, Nat.cast_zero]
  have h0 : ∑ u : ZMod p, (if u = 0 then 1 - (x : ℂ) else 0) *
      ZMod.stdAddChar (u * -a) = 1 - x := by
    simp [ite_mul, AddChar.map_zero_eq_one]
  calc
    _ = ∑ u : ZMod p, ((x : ℂ) * ZMod.stdAddChar (u * -a) +
          (if u = 0 then 1 - (x : ℂ) else 0) * ZMod.stdAddChar (u * -a) -
          I * y * ((D.φ u : ℂ) * ZMod.stdAddChar (u * -a))) := by
      rw [ZMod.dft_apply]
      refine sum_congr rfl fun u _ => ?_
      simp only [wtFourier, x, y, smul_eq_mul, mul_neg]
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h0, hs]
      have hp0 : (p : ℂ) ≠ 0 := NeZero.ne _
      change _ = (p : ℂ) * ↑((if a = 0 then x else 0) + (1 - x) / p - y / p * D.T a)
      push_cast
      rw [D.coe_T]
      split <;> field_simp <;> ring_nf <;> simp only [mul_comm a, Complex.ofReal_zero, mul_zero, add_zero]

theorem wt_inverse_sum (s t : ℝ) (a : ZMod p) :
    (D.wt s t a : ℂ) = (p : ℂ)⁻¹ *
      ∑ u : ZMod p, D.wtFourier s t u * ZMod.stdAddChar (-(a * u)) := by
  have h := D.wt_inversion s t a
  rw [ZMod.dft_apply] at h
  rw [← inv_mul_cancel_left₀ (NeZero.ne (p : ℂ)) (D.wt s t a : ℂ), ← h]
  refine congrArg ((p : ℂ)⁻¹ * ·) (sum_congr rfl fun u _ => ?_)
  rw [smul_eq_mul, mul_comm u a, mul_comm]

theorem wt_fourier (s t : ℝ) (u : ZMod p) :
    (∑ a : ZMod p, (D.wt s t a : ℂ) * ZMod.stdAddChar (u * a)) = D.wtFourier s t u := by
  have h := congrFun (ZMod.dft_dft (D.wtFourier s t)) (-u)
  rw [ZMod.dft_apply] at h
  simp only [D.wt_inversion, smul_eq_mul, mul_neg, neg_neg] at h
  apply mul_left_cancel₀ (NeZero.ne (p : ℂ))
  rw [← h, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_comm a u]
  ring

theorem wt_sum (s t : ℝ) : ∑ a : ZMod p, D.wt s t a = 1 := by
  have h := D.wt_fourier s t 0
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, wtFourier, ite_true, D.φ_zero,
    Complex.ofReal_zero, mul_zero, sub_zero, add_sub_cancel] at h
  exact_mod_cast h

theorem wt_char (s t : ℝ) (n : ZMod p) (hn : n ≠ 0 → D.φ n = 1) :
    (∑ a : ZMod p, (D.wt s t a : ℂ) * ZMod.stdAddChar (n * a)) =
      if n = 0 then 1 else Complex.exp (-((s : ℂ) + (t : ℂ) * Complex.I)) := by
  rw [D.wt_fourier, wtFourier]
  by_cases h : n = 0
  · simp [h]
  · rw [ite_eq_right h, hn h, ite_eq_right h, neg_add, ← neg_mul, Complex.exp_add,
      ← Complex.ofReal_neg, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring

/-- At real times every frequency admits the usual uniform-walk formula. -/
theorem wt_real_char (s : ℝ) (n : ZMod p) :
    (∑ a : ZMod p, (D.wt s 0 a : ℂ) * ZMod.stdAddChar (n * a)) =
      if n = 0 then 1 else (Real.exp (-s) : ℂ) := by
  rw [D.wt_fourier, wtFourier]
  by_cases h : n = 0 <;> simp [h]

theorem wt_zero (s t : ℝ) :
    D.wt s t 0 = (1 + (p - 1 : ℝ) * Real.exp (-s) * Real.cos t) / p := by
  rw [← Intersective.wt_zero]
  simp [wt, Intersective.wt]

theorem wt_zero_pos (hR : 0 < R) (s t : ℝ)
    (hsec : Real.sqrt ((R : ℝ) * p) * |t| ≤ s) : 0 < D.wt s t 0 := by
  rw [D.wt_zero, ← Intersective.wt_zero]
  apply Intersective.wt_zero_pos
  refine le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (abs_nonneg t)) hsec
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hR)

theorem wt_nonneg (hR : 0 < R) (s t : ℝ)
    (hsec : Real.sqrt ((R : ℝ) * p) * |t| ≤ s) (a : ZMod p) : 0 ≤ D.wt s t a := by
  by_cases ha : a = 0
  · exact ha.symm ▸ (D.wt_zero_pos hR s t hsec).le
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hs := Real.exp_pos s
  have h : (p : ℝ) * Real.exp s * D.wt s t a =
      Real.exp s - (Real.cos t + D.T a * Real.sin t) := by
    rw [wt, ite_eq_right ha, Real.exp_neg]
    field_simp
    ring
  rw [← mul_nonneg_iff_of_pos_left (mul_pos hp hs), h, sub_nonneg]
  calc
    _ ≤ Real.cos t + |D.T a| * |Real.sin t| := by
      rw [← abs_mul]
      exact add_le_add_right (le_abs_self _) _
    _ ≤ 1 + Real.sqrt ((R : ℝ) * p) * |t| := add_le_add (Real.cos_le_one _)
      (mul_le_mul (D.T_bound hR a) Real.abs_sin_le_abs (abs_nonneg _) (Real.sqrt_nonneg _))
    _ ≤ s + 1 := by linarith
    _ ≤ Real.exp s := Real.add_one_le_exp _

end DigitSign
end Intersective
