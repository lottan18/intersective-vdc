/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
/-
Ported from google-deepmind/formal-papers-2021, commit
19d42a7952af47e6f1061c8405fbd36bf20710e8 (Apache 2.0).
Extracted the multiplicity sum from TauCeti.Algebra.Polynomial.Roots, the
Taylor decomposition from PaperLib.Data.ZMod.CongruenceRootBound and the
primitive derivative lemmas from Papers.arxiv_2107_14536.VinogradovCompleteSum.
Changes include the local namespace, reduced dependencies, and direct use
of coefficients to test whether the reduction is zero.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Content

/-! # Primitive parts of the polynomial and its derivative -/
noncomputable section
open Polynomial
namespace Intersective.CN

variable {R : Type*} [CommRing R] [IsDomain R] in
theorem sum_rootMultiplicity_le_natDegree (f : R[X]) (s : Finset R) :
    ∑ a ∈ s, f.rootMultiplicity a ≤ f.natDegree := by
  classical
  calc ∑ a ∈ s, f.rootMultiplicity a
      = ∑ a ∈ s, f.roots.count a := Finset.sum_congr rfl fun _ _ ↦ (count_roots f).symm
    _ ≤ ∑ a ∈ f.roots.toFinset, f.roots.count a :=
        Finset.sum_le_sum_of_ne_zero fun _ _ ha ↦
          Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero ha))
    _ = f.roots.card := Multiset.toFinset_sum_count_eq f.roots
    _ ≤ f.natDegree := card_roots' f

def isPrimitiveModPrime (f : ℤ[X]) (p : ℕ) : Prop :=
  f.map (Int.castRingHom (ZMod p)) ≠ 0

/-- Unfolding characterization of `isPrimitiveModPrime`. -/
lemma isPrimitiveModPrime_def (f : ℤ[X]) (p : ℕ) :
    isPrimitiveModPrime f p ↔ f.map (Int.castRingHom (ZMod p)) ≠ 0 :=
  Iff.rfl

lemma isPrimitiveModPrime_iff_exists_not_dvd_coeff (f : ℤ[X]) (p : ℕ) :
    isPrimitiveModPrime f p ↔ ∃ k, ¬ ((p : ℤ) ∣ f.coeff k) := by
  rw [isPrimitiveModPrime, ne_eq, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff, not_forall]
  simp only [coeff_map, coeff_zero, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma isPrimitiveModPrime_iff_not_C_dvd (f : ℤ[X]) (p : ℕ) :
    isPrimitiveModPrime f p ↔ ¬ C (p : ℤ) ∣ f := by
  rw [isPrimitiveModPrime_iff_exists_not_dvd_coeff, C_dvd_iff_dvd_coeff, not_forall]

lemma coeff_comp_C_mul_X (T : ℤ[X]) (a : ℤ) (k : ℕ) :
    (T.comp (C a * X)).coeff k = a ^ k * T.coeff k := by
  conv_lhs => rw [T.as_sum_range_C_mul_X_pow]
  rw [sum_comp]
  simp only [mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← map_mul,
    finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · ring
  · rw [coeff_eq_zero_of_natDegree_lt (not_lt.mp hk), mul_zero]

theorem exists_taylorShift_content_decomp {f : ℤ[X]} {p : ℕ} [Fact p.Prime] {r₀ : ℤ}
    (hf : isPrimitiveModPrime f p)
    (hm : 1 ≤ rootMultiplicity (r₀ : ZMod p) (f.map (Int.castRingHom (ZMod p)))) :
    ∃ (l : ℕ) (g : ℤ[X]),
      1 ≤ l ∧
      l ≤ rootMultiplicity (r₀ : ZMod p) (f.map (Int.castRingHom (ZMod p))) ∧
      isPrimitiveModPrime g p ∧
      (g.map (Int.castRingHom (ZMod p))).natDegree ≤ l ∧
      f.comp (C r₀ + C (p : ℤ) * X) = C ((p : ℤ) ^ l) * g := by
  classical
  have hp : p.Prime := Fact.out
  set r : ZMod p := (r₀ : ZMod p)
  set fbar := f.map (Int.castRingHom (ZMod p))
  set m := rootMultiplicity r fbar
  set T := f.taylor r₀
  set F := f.comp (C r₀ + C (p : ℤ) * X)
  have hF_eq : F = T.comp (C (p : ℤ) * X) := by
    dsimp only [F, T]; rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, add_comm]
  have hF_coeff : ∀ k : ℕ, F.coeff k = (p : ℤ) ^ k * T.coeff k := fun k ↦ by
    rw [hF_eq, coeff_comp_C_mul_X]
  have hT_map : T.map (Int.castRingHom (ZMod p)) = fbar.taylor r := by
    dsimp only [T, fbar, r]; rw [map_taylor]; rfl
  have hT_ne : fbar.taylor r ≠ 0 := (taylor_eq_zero r fbar).not.mpr hf
  have hT_trail : (fbar.taylor r).natTrailingDegree = m := by
    dsimp only [m]; rw [rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have hp_dvd_T0 : (p : ℤ) ∣ T.coeff 0 := by
    have hcoeff0 : (fbar.taylor r).coeff 0 = 0 :=
      coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rw [← hT_map, coeff_map] at hcoeff0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hcoeff0)
  have hp_ndvd_Tm : ¬ ((p : ℤ) ∣ T.coeff m) := by
    have hcoeffm : (fbar.taylor r).coeff m ≠ 0 :=
      hT_trail ▸ coeff_natTrailingDegree_ne_zero.mpr hT_ne
    rw [← hT_map, coeff_map] at hcoeffm
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hcoeffm)
  have hp1_dvd_F : ∀ k : ℕ, (p : ℤ) ^ 1 ∣ F.coeff k := fun k ↦ by
    rw [pow_one, hF_coeff]
    rcases k with _ | k
    · simpa using hp_dvd_T0
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ k.succ_ne_zero) _
  have hpm1_ndvd_Fm : ¬ ((p : ℤ) ^ (m + 1) ∣ F.coeff m) := fun hdvd ↦ by
    rw [hF_coeff, pow_succ] at hdvd
    exact hp_ndvd_Tm ((mul_dvd_mul_iff_left (pow_ne_zero m (Int.natCast_ne_zero.mpr hp.ne_zero))).mp
      hdvd)
  let S : Finset ℕ := (Finset.range (m + 1)).filter fun e ↦ ∀ k : ℕ, (p : ℤ) ^ e ∣ F.coeff k
  have h1_mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp1_dvd_F⟩
  let l := S.max' ⟨1, h1_mem⟩
  have hl_mem : l ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
  have hl1 : 1 ≤ l := Finset.le_max' S 1 h1_mem
  have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1)
  have hl_dvd : ∀ k : ℕ, (p : ℤ) ^ l ∣ F.coeff k := (Finset.mem_filter.mp hl_mem).2
  let g : ℤ[X] := F.sum fun k c ↦ monomial k (c / (p : ℤ) ^ l)
  have hg_coeff : ∀ k : ℕ, g.coeff k = F.coeff k / (p : ℤ) ^ l := fun k ↦ by
    simp only [g, sum_def, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [notMem_support_iff.mp hk, Int.zero_ediv]
  have hmul_eq : C ((p : ℤ) ^ l) * g = F := by
    ext k; rw [coeff_C_mul, hg_coeff, Int.mul_ediv_cancel' (hl_dvd k)]
  have hg_prim : isPrimitiveModPrime g p := by
    rw [isPrimitiveModPrime_iff_exists_not_dvd_coeff]
    by_contra! hall
    have hsucc_dvd : ∀ k : ℕ, (p : ℤ) ^ (l + 1) ∣ F.coeff k := fun k ↦ by
      rw [← Int.mul_ediv_cancel' (hl_dvd k), ← hg_coeff k, pow_succ]
      exact mul_dvd_mul_left _ (hall k)
    rcases eq_or_lt_of_le hlm with hlm_eq | hl_lt
    · rw [hlm_eq] at hsucc_dvd; exact hpm1_ndvd_Fm (hsucc_dvd m)
    · exact absurd (Finset.le_max' S (l + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc_dvd⟩))
        (Nat.not_succ_le_self l)
  have hdeg_le : (g.map (Int.castRingHom (ZMod p))).natDegree ≤ l := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hpow_k : (p : ℤ) ^ (l + 1) ∣ F.coeff k := by
      rw [hF_coeff]; exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) _
    have hpow_l_ne : (p : ℤ) ^ l ≠ 0 := pow_ne_zero l (Int.natCast_ne_zero.mpr hp.ne_zero)
    rw [← hmul_eq, coeff_C_mul, pow_succ] at hpow_k
    exact (mul_dvd_mul_iff_left hpow_l_ne).mp hpow_k
  exact ⟨l, g, hl1, hlm, hg_prim, hdeg_le, hmul_eq.symm⟩

lemma pow_not_dvd_of_gt_natAbs {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : c ≠ 0)
    {e : ℕ} (he : c.natAbs < e) : ¬ ((p : ℤ) ^ e ∣ c) := by
  intro hdvd
  have h1 : p ^ e ∣ c.natAbs := Int.natAbs_dvd_natAbs.mpr (by simpa using hdvd)
  have hle : p ^ e ≤ c.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h1
  have h2 : e < 2 ^ e := e.lt_two_pow_self
  have h3 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
  omega

noncomputable def pValPoly (p : ℕ) (h : ℤ[X]) : ℕ :=
  ((Finset.range ((h.coeff h.natDegree).natAbs + 1)).filter
    fun e ↦ ∀ r ∈ h.support, (p : ℤ) ^ e ∣ h.coeff r).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩

noncomputable def pPrimPart (p : ℕ) (h : ℤ[X]) : ℤ[X] :=
  h.sum fun r c ↦ monomial r (c / (p : ℤ) ^ pValPoly p h)

lemma coeff_pPrimPart (p : ℕ) (h : ℤ[X]) (r : ℕ) :
    (pPrimPart p h).coeff r = h.coeff r / (p : ℤ) ^ pValPoly p h := by
  by_cases hr : r ∈ h.support
  · simp [pPrimPart, sum_def, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq, hr]
  · have hr0 : h.coeff r = 0 := notMem_support_iff.mp hr
    simp [pPrimPart, sum_def, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq, hr, hr0]

lemma pPrimPart_spec {p : ℕ} (hp : p.Prime) {h : ℤ[X]} (hh : h ≠ 0) :
    h = C ((p : ℤ) ^ pValPoly p h) * pPrimPart p h ∧
      isPrimitiveModPrime (pPrimPart p h) p ∧
      (pPrimPart p h).natDegree = h.natDegree ∧
      (∀ e : ℕ, e ≤ pValPoly p h ↔ ∀ r : ℕ, (p : ℤ) ^ e ∣ h.coeff r) := by
  have hlc : h.coeff h.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh
  let S : Finset ℕ := (Finset.range ((h.coeff h.natDegree).natAbs + 1)).filter
    fun e ↦ ∀ r ∈ h.support, (p : ℤ) ^ e ∣ h.coeff r
  have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩
  have ht_mem : pValPoly p h ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have hall_dvd : ∀ e : ℕ, (∀ r ∈ h.support, (p : ℤ) ^ e ∣ h.coeff r) ↔
      (∀ r : ℕ, (p : ℤ) ^ e ∣ h.coeff r) := fun e ↦
    ⟨fun H r ↦ if hr : r ∈ h.support then H r hr
      else by rw [notMem_support_iff.mp hr]; exact dvd_zero _,
     fun H r _ ↦ H r⟩
  have ht_dvd : ∀ r : ℕ, (p : ℤ) ^ pValPoly p h ∣ h.coeff r :=
    (hall_dvd _).mp (Finset.mem_filter.mp ht_mem).2
  have hmem_S : ∀ e : ℕ, (∀ r : ℕ, (p : ℤ) ^ e ∣ h.coeff r) → e ∈ S := by
    intro e hall
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (hall_dvd e).mpr hall⟩
    by_contra! hge
    exact pow_not_dvd_of_gt_natAbs hp hlc (by omega) (hall h.natDegree)
  have hle_iff : ∀ e : ℕ, e ≤ pValPoly p h ↔ ∀ r : ℕ, (p : ℤ) ^ e ∣ h.coeff r := fun e ↦
    ⟨fun hle r ↦ dvd_trans (pow_dvd_pow (p : ℤ) hle) (ht_dvd r),
     fun hall ↦ Finset.le_max' S e (hmem_S e hall)⟩
  have hmul : C ((p : ℤ) ^ pValPoly p h) * pPrimPart p h = h := by
    ext r
    rw [coeff_C_mul, coeff_pPrimPart, Int.mul_ediv_cancel' (ht_dvd r)]
  have hprim : isPrimitiveModPrime (pPrimPart p h) p := by
    rw [isPrimitiveModPrime_iff_exists_not_dvd_coeff]
    by_contra! hall
    have hsucc : ∀ r : ℕ, (p : ℤ) ^ (pValPoly p h + 1) ∣ h.coeff r := fun r ↦ by
      conv_rhs => rw [← hmul]
      rw [coeff_C_mul, pow_succ]
      exact mul_dvd_mul_left _ (hall r)
    have hle := (hle_iff (pValPoly p h + 1)).mpr hsucc
    omega
  have hdeg : (pPrimPart p h).natDegree = h.natDegree := by
    have hp_ne : C ((p : ℤ) ^ pValPoly p h) ≠ 0 :=
      C_ne_zero.mpr (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))
    have hpp_ne : pPrimPart p h ≠ 0 := fun h0 ↦ hh (by rw [← hmul, h0, mul_zero])
    have hnd := Polynomial.natDegree_mul hp_ne hpp_ne
    rw [Polynomial.natDegree_C, zero_add] at hnd
    exact hnd.symm.trans (congrArg Polynomial.natDegree hmul)
  exact ⟨hmul.symm, hprim, hdeg, hle_iff⟩

lemma eq_of_C_prime_pow_mul_eq {p a b : ℕ} (hp : p.Prime) {q₁ q₂ : ℤ[X]}
    (hq₁ : isPrimitiveModPrime q₁ p) (hq₂ : isPrimitiveModPrime q₂ p)
    (heq : C ((p : ℤ) ^ a) * q₁ = C ((p : ℤ) ^ b) * q₂) : q₁ = q₂ := by
  have hlt_absurd : ∀ {u v : ℕ} {r₁ r₂ : ℤ[X]}, isPrimitiveModPrime r₁ p →
      u < v → C ((p : ℤ) ^ u) * r₁ = C ((p : ℤ) ^ v) * r₂ → False := by
    intro u v r₁ r₂ hr₁ huv h
    obtain ⟨d, hd, rfl⟩ : ∃ d, 1 ≤ d ∧ v = u + d := ⟨v - u, by omega, by omega⟩
    have hpu : C ((p : ℤ) ^ u) ≠ 0 :=
      C_ne_zero.mpr (pow_ne_zero u (Int.natCast_ne_zero.mpr hp.ne_zero))
    rw [pow_add, C_mul, mul_assoc] at h
    have hr1_eq := mul_left_cancel₀ hpu h
    have hdvd : C (p : ℤ) ∣ r₁ := by
      rw [hr1_eq, show d = 1 + (d - 1) by omega, pow_add, pow_one, C_mul, mul_assoc]
      exact dvd_mul_right _ _
    exact (isPrimitiveModPrime_iff_not_C_dvd r₁ p).mp hr₁ hdvd
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (hlt_absurd hq₁ hlt heq).elim
    · rfl
    · exact (hlt_absurd hq₂ hgt heq.symm).elim
  subst hab
  exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero a (Int.natCast_ne_zero.mpr hp.ne_zero))) heq

lemma coeff_comp_C_add_C_mul_X (f : ℤ[X]) (u a : ℤ) (r : ℕ) :
    (f.comp (C u + C a * X)).coeff r = a ^ r * (f.taylor u).coeff r := by
  have hcomp : f.comp (C u + C a * X) = (f.taylor u).comp (C a * X) := by
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, add_comm]
  rw [hcomp]
  conv_lhs => rw [(f.taylor u).as_sum_range_C_mul_X_pow]
  rw [sum_comp]
  simp only [mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← map_mul,
    finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hr
  · ring
  · rw [coeff_eq_zero_of_natDegree_lt (not_lt.mp hr), mul_zero]

lemma natDegree_comp_linear_le (f : ℤ[X]) (u a : ℤ) :
    (f.comp (C u + C a * X)).natDegree ≤ f.natDegree := by
  have hlin : (C u + C a * X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  exact Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul_left f.natDegree hlin).trans (Nat.mul_one _).le)


def IsPrimPolyUpTo (k p : ℕ) (f : ℤ[X]) : Prop :=
  f.natDegree ≤ k ∧ f.coeff 0 = 0 ∧ ∃ j ∈ Finset.Icc 1 k, ¬ ((p : ℤ) ∣ f.coeff j)

noncomputable def derivDegMod (p : ℕ) (f : ℤ[X]) : ℕ :=
  ((pPrimPart p f.derivative).map (Int.castRingHom (ZMod p))).natDegree

lemma deriv_ne_zero_of_isPrimPolyUpTo {k p : ℕ} (_hp : p.Prime) {f : ℤ[X]}
    (hf : IsPrimPolyUpTo k p f) : f.derivative ≠ 0 := by
  rcases hf.2.2 with ⟨j₀, hj₀_mem, hj₀_ndvd⟩
  have hj₀1 : 1 ≤ j₀ := (Finset.mem_Icc.mp hj₀_mem).1
  have hc_ne : f.coeff j₀ ≠ 0 := fun h0 ↦ hj₀_ndvd (by simp [h0])
  intro h0
  have hcoeff := congr_arg (fun q : ℤ[X] ↦ q.coeff (j₀ - 1)) h0
  rw [coeff_zero, coeff_derivative, Nat.sub_add_cancel hj₀1] at hcoeff
  have hj_ne : (j₀ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (((j₀ - 1 : ℕ) : ℤ) + 1) = (j₀ : ℤ) := by
    rw [Nat.cast_sub hj₀1, Nat.cast_one, sub_add_cancel]
  rw [hcast] at hcoeff
  exact mul_ne_zero hc_ne hj_ne hcoeff

lemma pow_pValPoly_deriv_le {k p : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hf : IsPrimPolyUpTo k p f) : p ^ pValPoly p f.derivative ≤ k := by
  have hd_ne := deriv_ne_zero_of_isPrimPolyUpTo hp hf
  obtain ⟨_, _, _, hle_iff⟩ := pPrimPart_spec hp hd_ne
  rcases hf.2.2 with ⟨j₀, hj₀_mem, hj₀_ndvd⟩
  obtain ⟨hj₀1, hj₀k⟩ := Finset.mem_Icc.mp hj₀_mem
  have hdvd : (p : ℤ) ^ pValPoly p f.derivative ∣ f.coeff j₀ * (j₀ : ℤ) := by
    have h := (hle_iff (pValPoly p f.derivative)).mp le_rfl (j₀ - 1)
    rwa [coeff_derivative, Nat.sub_add_cancel hj₀1, Nat.cast_sub hj₀1, Nat.cast_one,
      sub_add_cancel] at h
  have hdvd_nat : p ^ pValPoly p f.derivative ∣ (f.coeff j₀).natAbs * j₀ := by
    have h1 : (p ^ pValPoly p f.derivative : ℤ).natAbs ∣ (f.coeff j₀ * (j₀ : ℤ)).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdvd
    have hp_abs : (p ^ pValPoly p f.derivative : ℤ).natAbs = p ^ pValPoly p f.derivative := by
      rw [← Nat.cast_pow, Int.natAbs_natCast]
    rwa [hp_abs, Int.natAbs_mul, Int.natAbs_natCast] at h1
  have hnot_abs : ¬ (p ∣ (f.coeff j₀).natAbs) := fun hd ↦
    hj₀_ndvd (Int.natAbs_dvd_natAbs.mp hd)
  have hcop : Nat.Coprime (p ^ pValPoly p f.derivative) (f.coeff j₀).natAbs :=
    (hp.coprime_iff_not_dvd.mpr hnot_abs).pow_left _
  exact (Nat.le_of_dvd hj₀1 (hcop.dvd_of_dvd_mul_left hdvd_nat)).trans hj₀k

lemma derivDegMod_le_pred {k p : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hf : IsPrimPolyUpTo k p f) : derivDegMod p f ≤ k - 1 := by
  have hd_ne := deriv_ne_zero_of_isPrimPolyUpTo hp hf
  obtain ⟨_, _, hdeg, _⟩ := pPrimPart_spec hp hd_ne
  refine Polynomial.natDegree_map_le.trans (hdeg.le.trans ?_)
  rcases eq_or_ne f.natDegree 0 with h0 | hne
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, derivative_C, natDegree_zero]; omega
  · have := Polynomial.natDegree_derivative_lt hne; have := hf.1; omega

end Intersective.CN
