/-
Adapted from Google DeepMind Formal Papers, licensed under Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/6dd67a89b48d42cb9023f599d9554b65ef5cd032/PaperLib/NumberTheory/LegendreSymbol/GaussSum.lean

This copy extracts the signed quadratic Gauss sum proof and replaces TauCeti
dependencies by local proofs for the project's release of mathlib.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

/-! # Gauss's exact sign determination for the quadratic sum -/

section PrimitiveRootSquareSum

open Finset

private def qBinomAux {R : Type*} [CommRing R] (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q ^ (k + 1) * qBinomAux q n (k + 1) + qBinomAux q n k

private lemma qBinomAux_zero_right {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qBinomAux q n 0 = 1 := by cases n <;> rfl

private lemma qBinomAux_eq_zero_of_lt {R : Type*} [CommRing R] (q : R) {n k : ℕ} (h : n < k) :
    qBinomAux q n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [qBinomAux, ih (by omega), ih (by omega), mul_zero, add_zero]

private lemma qBinomAux_mul_one_sub_pow {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    (1 - q ^ (n - k)) * qBinomAux q n k = (1 - q ^ (k + 1)) * qBinomAux q n (k + 1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [qBinomAux]
  | succ n ih =>
    cases k with
    | zero =>
      have ih0 := ih 0
      simp only [Nat.sub_zero, qBinomAux_zero_right, mul_one, zero_add] at ih0
      simp only [Nat.sub_zero, qBinomAux, qBinomAux_zero_right, mul_one, pow_succ', zero_add]
      linear_combination q * ih0
    | succ k =>
      rw [Nat.succ_sub_succ]
      rcases lt_or_ge n (k + 1) with hlt | hge
      · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, sub_self, zero_mul,
          qBinomAux_eq_zero_of_lt q (by omega : n + 1 < k + 2), mul_zero]
      · have ih1 := ih k
        have ih2 := ih (k + 1)
        simp only [qBinomAux]
        rw [show n - k = n - (k + 1) + 1 by omega, pow_add, pow_one, pow_add _ k 1,
          pow_one] at ih1 ⊢
        rw [show k + 1 + 1 = k + 2 from rfl, pow_add _ k 2, sq] at ih2 ⊢
        linear_combination ih1 + q ^ k * (q * q) * ih2

private lemma qBinomAux_succ_succ_mul_left {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    qBinomAux q (n + 1) (k + 1) = qBinomAux q n (k + 1) + q ^ (n - k) * qBinomAux q n k := by
  simp only [qBinomAux]
  linear_combination qBinomAux_mul_one_sub_pow q n k

private lemma qBinomAux_absorption {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    (1 - q ^ (n + 1 - k)) * qBinomAux q (n + 1) k = (1 - q ^ (n + 1)) * qBinomAux q n k := by
  cases k with
  | zero => simp [qBinomAux_zero_right]
  | succ j =>
    by_cases hjn : j ≤ n
    · have hpow : q ^ (n - j) * q ^ (j + 1) = q ^ (n + 1) := by
        rw [← pow_add, show n - j + (j + 1) = n + 1 by omega]
      rw [Nat.succ_sub_succ_eq_sub, qBinomAux_succ_succ_mul_left]
      linear_combination
        q ^ (n - j) * qBinomAux_mul_one_sub_pow q n j - qBinomAux q n (j + 1) * hpow
    · push Not at hjn
      rw [qBinomAux_eq_zero_of_lt q (Nat.succ_lt_succ hjn),
        qBinomAux_eq_zero_of_lt q (Nat.lt_succ_of_lt hjn), mul_zero, mul_zero]

private def gaussAltSumAux {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), (-1) ^ k * qBinomAux q n k

private lemma gaussAltSumAux_add_two {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    gaussAltSumAux q (n + 2) = (1 - q ^ (n + 1)) * gaussAltSumAux q n := by
  have hsucc (m : ℕ) : gaussAltSumAux q (m + 1) =
      ∑ k ∈ range (m + 1), (-1) ^ k * (1 - q ^ (m - k)) * qBinomAux q m k := by
    have h1a := sum_range_succ' (fun k ↦ (-1 : R) ^ k * qBinomAux q m k) (m + 1)
    have h1b := sum_range_succ (fun k ↦ (-1 : R) ^ k * qBinomAux q m k) (m + 1)
    rw [pow_zero, qBinomAux_zero_right, mul_one] at h1a
    rw [qBinomAux_eq_zero_of_lt q (Nat.lt_succ_self m), mul_zero, add_zero] at h1b
    rw [gaussAltSumAux, sum_range_succ']
    simp only [pow_zero, qBinomAux_zero_right, mul_one, qBinomAux_succ_succ_mul_left, mul_add,
      sum_add_distrib]
    have hsum : ∑ k ∈ range (m + 1), (-1) ^ k * (1 - q ^ (m - k)) * qBinomAux q m k =
        ∑ k ∈ range (m + 1), (-1) ^ k * qBinomAux q m k +
          ∑ k ∈ range (m + 1), (-1) ^ (k + 1) * (q ^ (m - k) * qBinomAux q m k) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    linear_combination -h1a + h1b - hsum
  rw [hsucc (n + 1), sum_congr rfl fun k _ ↦ show
      (-1) ^ k * (1 - q ^ (n + 1 - k)) * qBinomAux q (n + 1) k =
        (1 - q ^ (n + 1)) * ((-1) ^ k * qBinomAux q n k) by
      linear_combination (-1 : R) ^ k * qBinomAux_absorption q n k,
    ← mul_sum, sum_range_succ, qBinomAux_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero, add_zero,
    gaussAltSumAux]

private lemma gaussAltSumAux_two_mul {R : Type*} [CommRing R] (q : R) (r : ℕ) :
    gaussAltSumAux q (2 * r) = ∏ j ∈ range r, (1 - q ^ (2 * j + 1)) := by
  induction r with
  | zero => simp [gaussAltSumAux, qBinomAux]
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by ring, gaussAltSumAux_add_two, ih, prod_range_succ,
      mul_comm]

private lemma sum_pow_add_sq_eq_sum_pow_sq {R : Type*} [CommRing R] {r : ℕ} {ζ : R}
    (hζ : ζ ^ (2 * r + 1) = 1) :
    ∑ k ∈ range (2 * r + 1), ζ ^ ((k + r + 1) ^ 2) = ∑ x ∈ range (2 * r + 1), ζ ^ (x ^ 2) := by
  have hmod (a : ℕ) : ζ ^ (a ^ 2) = ζ ^ ((a % (2 * r + 1)) ^ 2) := by
    conv_lhs => rw [← Nat.div_add_mod a (2 * r + 1)]
    set q := a / (2 * r + 1); set rem := a % (2 * r + 1)
    have hexp : ((2 * r + 1) * q + rem) ^ 2 =
        (2 * r + 1) * ((2 * r + 1) * q ^ 2 + 2 * q * rem) + rem ^ 2 := by ring
    rw [hexp, pow_add, pow_mul, hζ, one_pow, one_mul]
  have hinv (x : ℕ) (hx : x < 2 * r + 1) :
      ((x + (r + 1)) % (2 * r + 1) + r) % (2 * r + 1) = x := by
    rw [Nat.mod_add_mod, show x + (r + 1) + r = (2 * r + 1) + x by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hx]
  refine sum_bij (fun k _ ↦ (k + r + 1) % (2 * r + 1))
    (fun k _ ↦ mem_range.mpr (Nat.mod_lt _ (by omega))) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun x hx ↦ ⟨(x + r) % (2 * r + 1), mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩)
    (fun k _ ↦ hmod (k + r + 1))
  · have := congrArg (fun t ↦ (t + r) % (2 * r + 1)) h
    simpa only [Nat.add_assoc, hinv _ (mem_range.mp hk₁), hinv _ (mem_range.mp hk₂)] using this
  · rw [Nat.add_assoc, Nat.mod_add_mod, show x + r + (r + 1) = (2 * r + 1) + x by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.mp hx)]

private lemma prod_odd_sub_eq_neg_one_pow_mul_prod_Icc {R : Type*} [CommRing R] {r : ℕ} {ζ η : R}
    (hζ : ζ ^ (2 * r + 1) = 1) (hη : η ^ (2 * r + 1) = 1) (hζη : ζ * η = 1) :
    ∏ j ∈ range r, (ζ ^ (2 * j + 1) - η ^ (2 * j + 1)) =
      (-1) ^ (r / 2) * ∏ k ∈ Icc 1 r, (ζ ^ k - η ^ k) := by
  let f : ℕ → ℕ := fun j ↦ if 2 * j + 1 ≤ r then 2 * j + 1 else 2 * r - 2 * j
  have hite : ∏ j ∈ range r, (if 2 * j + 1 ≤ r then (1 : R) else -1) = (-1) ^ (r / 2) := by
    rw [prod_ite, prod_const_one, one_mul, prod_const]; congr 1
    rw [show filter (fun j ↦ ¬ 2 * j + 1 ≤ r) (range r) = Ico ((r + 1) / 2) r by
      ext j; simp only [mem_filter, mem_range, mem_Ico]; omega, Nat.card_Ico]
    omega
  have hbij : ∏ k ∈ Icc 1 r, (ζ ^ k - η ^ k) =
      ∏ j ∈ range r,
        (if 2 * j + 1 ≤ r then 1 else -1 : R) * (ζ ^ (2 * j + 1) - η ^ (2 * j + 1)) := by
    symm; refine prod_bij (fun j _ ↦ f j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · rw [mem_range] at hj; rw [mem_Icc]; dsimp only [f]; split_ifs <;> omega
    · rw [mem_range] at hj₁ hj₂; dsimp only [f] at h; split_ifs at h <;> omega
    · rw [mem_Icc] at hk
      refine ⟨if k % 2 = 1 then k / 2 else r - k / 2, mem_range.mpr (by split_ifs <;> omega), ?_⟩
      dsimp only [f]; split_ifs <;> omega
    · rw [mem_range] at hj; dsimp only [f]; split_ifs with hle
      · ring
      · have hswap {a b : R} (ha : a ^ (2 * r + 1) = 1) (hab : a * b = 1) :
            a ^ (2 * r - 2 * j) = b ^ (2 * j + 1) := by
          rw [← mul_one (a ^ _), ← one_pow (2 * j + 1), ← hab, mul_pow, ← mul_assoc, ← pow_add,
            show 2 * r - 2 * j + (2 * j + 1) = 2 * r + 1 by omega, ha, one_mul]
        rw [hswap hζ hζη, hswap hη (mul_comm ζ η ▸ hζη)]; ring
  rw [hbij, prod_mul_distrib, ← mul_assoc, hite, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

private lemma qBinomAux_inv_sq_of_isPrimitiveRoot {F : Type*} [Field F] {r : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 * r + 1)) {k : ℕ} (hk : k ≤ 2 * r) :
    qBinomAux (ζ⁻¹ ^ 2) (2 * r) k = (-1) ^ k * ζ ^ (k * (k + 1)) := by
  induction k with
  | zero => simp [qBinomAux_zero_right]
  | succ k ih =>
    have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
    have h1 : 1 - (ζ⁻¹ ^ 2) ^ (k + 1) ≠ 0 := fun hsub ↦ by
      have heq : ζ ^ (2 * (k + 1)) = 1 := by
        rw [pow_mul]
        exact inv_eq_one.mp (by rw [← inv_pow, ← inv_pow]; exact (sub_eq_zero.mp hsub).symm)
      have hdvd := (Nat.coprime_two_right.mpr ⟨r, rfl⟩).dvd_of_dvd_mul_left
        (hζ.dvd_of_pow_eq_one (2 * (k + 1)) heq)
      have := Nat.le_of_dvd (Nat.succ_pos k) hdvd; omega
    have hprod : (ζ⁻¹ ^ 2) ^ (2 * r - k) * (ζ⁻¹ ^ 2) ^ (k + 1) = 1 := by
      rw [← pow_add, show 2 * r - k + (k + 1) = 2 * r + 1 by omega, ← pow_right_comm, inv_pow,
        hζ.pow_eq_one, inv_one, one_pow]
    have hunit : ζ ^ (2 * (k + 1)) * (ζ⁻¹ ^ 2) ^ (k + 1) = 1 := by
      rw [pow_mul, ← mul_pow, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, one_pow]
    have hrec := (qBinomAux_mul_one_sub_pow (ζ⁻¹ ^ 2) (2 * r) k).symm
    rw [show 1 - (ζ⁻¹ ^ 2) ^ (2 * r - k) = -(ζ ^ (2 * (k + 1)) * (1 - (ζ⁻¹ ^ 2) ^ (k + 1))) by
      linear_combination -(ζ ^ (2 * (k + 1))) * hprod + ((ζ⁻¹ ^ 2) ^ (2 * r - k) - 1) * hunit,
      ih (by omega)] at hrec
    have hcancel : (1 - (ζ⁻¹ ^ 2) ^ (k + 1)) *
        (qBinomAux (ζ⁻¹ ^ 2) (2 * r) (k + 1) - (-1) ^ (k + 1) * ζ ^ ((k + 1) * (k + 2))) = 0 := by
      rw [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring, pow_add, pow_succ (-1 : F)]
      linear_combination hrec
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left h1)

/-- **Gauss's primitive-root square sum identity (odd-exponent product form).** For any primitive
`(2 * r + 1)`-th root of unity `ζ` in a field `F`,
`∑ x ∈ range (2 * r + 1), ζ ^ (x ^ 2) = ∏ j ∈ range r, (ζ ^ (2 * j + 1) - ζ⁻¹ ^ (2 * j + 1))`. -/
theorem IsPrimitiveRoot.sum_pow_sq_eq_prod_odd {F : Type*} [Field F] {r : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 * r + 1)) :
    ∑ x ∈ Finset.range (2 * r + 1), ζ ^ (x ^ 2) =
      ∏ j ∈ Finset.range r, (ζ ^ (2 * j + 1) - ζ⁻¹ ^ (2 * j + 1)) := by
  have hpow_m : ζ ^ (2 * r + 1) = 1 := hζ.pow_eq_one
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hlhs : ∑ x ∈ range (2 * r + 1), ζ ^ (x ^ 2) =
      ζ ^ (r ^ 2) * gaussAltSumAux (ζ⁻¹ ^ 2) (2 * r) := by
    rw [← sum_pow_add_sq_eq_sum_pow_sq hpow_m, gaussAltSumAux, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [qBinomAux_inv_sq_of_isPrimitiveRoot hζ (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    have hsign : (-1 : F) ^ k * ((-1 : F) ^ k * ζ ^ (k * (k + 1))) = ζ ^ (k * (k + 1)) := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hexp : (k + r + 1) ^ 2 = (2 * r + 1) * (k + 1) + (r ^ 2 + k * (k + 1)) := by ring
    rw [hsign, ← pow_add, hexp, pow_add, pow_mul, hpow_m, one_pow, one_mul]
  have hsum_odd (n : ℕ) : ∑ j ∈ range n, (2 * j + 1) = n ^ 2 := by
    induction n with | zero => simp | succ n ih => rw [sum_range_succ, ih]; ring
  have hrhs : ζ ^ (r ^ 2) * ∏ j ∈ range r, (1 - (ζ⁻¹ ^ 2) ^ (2 * j + 1)) =
      ∏ j ∈ range r, (ζ ^ (2 * j + 1) - ζ⁻¹ ^ (2 * j + 1)) := by
    rw [← hsum_odd r, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    have hunit : ζ ^ (2 * j + 1) * ζ⁻¹ ^ (2 * j + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hζ0, one_pow]
    rw [sq (ζ⁻¹), mul_pow]
    linear_combination -ζ⁻¹ ^ (2 * j + 1) * hunit
  rw [hlhs, gaussAltSumAux_two_mul, hrhs]

/-- **Gauss's primitive-root square sum identity (consecutive-exponent product form).** For any
primitive `(2 * r + 1)`-th root of unity `ζ` in a field `F`,
`∑ x ∈ range (2 * r + 1), ζ ^ (x ^ 2) = (-1) ^ (r / 2) * ∏ k ∈ Icc 1 r, (ζ ^ k - ζ⁻¹ ^ k)`. -/
theorem IsPrimitiveRoot.sum_pow_sq_eq_prod_Icc {F : Type*} [Field F] {r : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 * r + 1)) :
    ∑ x ∈ Finset.range (2 * r + 1), ζ ^ (x ^ 2) =
      (-1) ^ (r / 2) * ∏ k ∈ Finset.Icc 1 r, (ζ ^ k - ζ⁻¹ ^ k) := by
  rw [hζ.sum_pow_sq_eq_prod_odd]
  exact prod_odd_sub_eq_neg_one_pow_mul_prod_Icc hζ.pow_eq_one
    (by rw [inv_pow, hζ.pow_eq_one, inv_one]) (mul_inv_cancel₀ (hζ.ne_zero (by omega)))

end PrimitiveRootSquareSum

namespace ZMod

open Complex Finset
open scoped Real

/-! ### Quadratic Gauss sums and Gauss's exact sign determination -/

/-- The quadratic Gauss sum `G(a, m) = ∑ x ∈ range m, exp (2 * π * I * a * x ^ 2 / m)` over `ℂ`. -/
noncomputable def quadGaussSum (a : ℤ) (m : ℕ) : ℂ :=
  ∑ x ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * a * (x : ℂ) ^ 2 / m)

/-- Defining finite sum formula for `ZMod.quadGaussSum`. -/
theorem quadGaussSum_def (a : ℤ) (m : ℕ) :
    quadGaussSum a m =
      ∑ x ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * a * (x : ℂ) ^ 2 / m) := by rfl

private lemma sum_val_eq_sum_range {m : ℕ} [NeZero m] (f : ℕ → ℂ) :
    ∑ x : ZMod m, f x.val = ∑ x ∈ range m, f x := by
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective m h) ?_ (fun _ _ => rfl)
  exact fun n hn => ⟨n, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hn)⟩

/-- For a nonzero modulus `m`, `quadGaussSum a m` equals the sum of `ZMod.stdAddChar (a * x ^ 2)`
over `x : ZMod m`. -/
theorem quadGaussSum_eq_sum_stdAddChar (a : ℤ) (m : ℕ) [NeZero m] :
    quadGaussSum a m = ∑ x : ZMod m, ZMod.stdAddChar ((a : ZMod m) * x ^ 2) := by
  rw [quadGaussSum_def, ← ZMod.sum_val_eq_sum_range]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [show ((a : ZMod m) * x ^ 2 : ZMod m) = ((a * (x.val : ℤ) ^ 2 : ℤ) : ZMod m) by simp,
    ZMod.stdAddChar_coe]; push_cast; ring_nf

private lemma conj_stdAddChar {m : ℕ} [NeZero m] (x : ZMod m) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
    ZMod.stdAddChar_apply]

/-- For odd `m` and `a` coprime to `m`, the squared modulus `conj (G(a, m)) * G(a, m)` equals `m`.
-/
theorem conj_mul_quadGaussSum_of_odd {a : ℤ} {m : ℕ} (hm : Odd m) (ha : a.gcd m = 1) :
    starRingEnd ℂ (quadGaussSum a m) * quadGaussSum a m = m := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  rw [quadGaussSum_eq_sum_stdAddChar, map_sum, sum_mul]
  simp_rw [conj_stdAddChar, mul_sum, ← AddChar.map_add_eq_mul]
  have hshift (y : ZMod m) :
      ∑ x : ZMod m, ZMod.stdAddChar (-((a : ZMod m) * y ^ 2) + (a : ZMod m) * x ^ 2) =
        ∑ z : ZMod m, ZMod.stdAddChar ((a : ZMod m) * z ^ 2) *
          ZMod.stdAddChar (y * (2 * (a : ZMod m) * z)) :=
    (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z ↦ by
      rw [Equiv.coe_addLeft, ← AddChar.map_add_eq_mul]; congr 1; ring).symm
  simp_rw [hshift]; rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m)]
  have hunit2 : IsUnit (2 : ZMod m) :=
    (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  have hunita : IsUnit (a : ZMod m) := by
    have hunita_abs : IsUnit (a.natAbs : ZMod m) := (ZMod.isUnit_iff_coprime a.natAbs m).mpr ha
    rcases Int.natAbs_eq a with h | h <;> rw [h]
    · rw [Int.cast_natCast]; exact hunita_abs
    · rw [Int.cast_neg, Int.cast_natCast, IsUnit.neg_iff]; exact hunita_abs
  have hzero (z : ZMod m) : 2 * (a : ZMod m) * z = 0 ↔ z = 0 :=
    (hunit2.mul hunita).mul_right_eq_zero
  simp [hzero, ZMod.card m]

private lemma exp_two_pi_I_div_pow_sub_inv_pow (m k : ℕ) :
    (exp (2 * π * I / m)) ^ k - (exp (2 * π * I / m))⁻¹ ^ k =
      2 * I * (Real.sin (2 * π * k / m) : ℂ) := by
  rw [← exp_natCast_mul, ← exp_neg, ← exp_natCast_mul,
    show (k : ℂ) * (2 * π * I / m) = ((2 * π * k / m : ℝ) : ℂ) * I by push_cast; ring,
    show (k : ℂ) * -(2 * π * I / m) = -(((2 * π * k / m : ℝ) : ℂ) * I) by push_cast; ring,
    ← neg_mul, ← ofReal_neg, exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
    ← ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring

/-- **Gauss's exact sign determination (`I`-power form).** For every odd natural number `m`,
`quadGaussSum 1 m = I ^ ((m - 1) / 2 % 2) * Real.sqrt m`. -/
theorem quadGaussSum_one_of_odd_eq_I_pow {m : ℕ} (hm : Odd m) :
    quadGaussSum 1 m = Complex.I ^ ((m - 1) / 2 % 2) * (Real.sqrt m : ℂ) := by
  obtain ⟨r, rfl⟩ := hm
  have hr : (2 * r + 1 - 1) / 2 = r := by omega
  rw [hr]; set m := 2 * r + 1
  let ζ : ℂ := exp (2 * π * I / m)
  let P : ℝ := ∏ k ∈ Icc 1 r, (2 * Real.sin (2 * π * k / m))
  have hζ : IsPrimitiveRoot ζ m := isPrimitiveRoot_exp m (by omega)
  have hsum : quadGaussSum 1 m = ∑ x ∈ range m, ζ ^ (x ^ 2) := by
    rw [quadGaussSum_def]
    refine sum_congr rfl fun x _ ↦
      by dsimp only [ζ]; rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have hprod : ∏ k ∈ Icc 1 r, (ζ ^ k - ζ⁻¹ ^ k) = I ^ r * (P : ℂ) := by
    calc ∏ k ∈ Icc 1 r, (ζ ^ k - ζ⁻¹ ^ k)
      _ = ∏ k ∈ Icc 1 r, (I * ((2 * Real.sin (2 * π * k / m) : ℝ) : ℂ)) :=
        prod_congr rfl fun k _ ↦ by rw [exp_two_pi_I_div_pow_sub_inv_pow m k]; push_cast; ring
      _ = I ^ r * (P : ℂ) := by
        rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← ofReal_prod]
  have hI : (-1 : ℂ) ^ (r / 2) * I ^ r = I ^ (r % 2) := by
    conv_lhs => arg 2; rw [← Nat.div_add_mod r 2]
    rw [pow_add, pow_mul, I_sq, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hG : quadGaussSum 1 m = I ^ (r % 2) * (P : ℂ) := by
    rw [hsum, hζ.sum_pow_sq_eq_prod_Icc, hprod, ← mul_assoc, hI]
  have hconj : starRingEnd ℂ (I ^ (r % 2) * (P : ℂ)) * (I ^ (r % 2) * (P : ℂ)) = (P ^ 2 : ℂ) := by
    rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2
    · simp [hr2, sq]
    · simp [hr2]; ring_nf; simp [I_sq]
  have hnorm := conj_mul_quadGaussSum_of_odd (a := 1) (m := m) ⟨r, rfl⟩ (by simp)
  rw [hG, hconj] at hnorm
  have hP_sq : P ^ 2 = (m : ℝ) := by exact_mod_cast hnorm
  have hP_nonneg : 0 ≤ P := prod_nonneg fun k hk ↦ by
    rw [mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hk_lt : (2 * k : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 * k < m)
    exact mul_nonneg zero_le_two (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos]))).le
  rw [hG, ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg m) hP_nonneg).mpr hP_sq.symm).symm]

end ZMod

