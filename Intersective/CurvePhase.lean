/-
Portions copyright (c) 2026 The PaperLib contributors.
Adapted from PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBridge,
revision dededb26c6db71b8847698487a26eecb6cfa095f, under the Apache License 2.0.
See LICENSE-PaperLib in the project root. This modified proof treats H(X₀),
multiplies the pole orders by deg H, and only proves the exponential sum estimate.
-/
module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier
import all PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBridge
import Intersective.CurvePlace
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ArtinSchreierWeil
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.Algebra.Polynomial.Bivariate.PowerGraphs
import TauCeti.Algebra.Polynomial.Bivariate.SchwartzZippel
import TauCeti.Algebra.Polynomial.Bivariate.Specialization
import TauCeti.Algebra.Polynomial.Bivariate.Vanishing
import TauCeti.FieldTheory.FunctionField.Consequences.PlaneModel
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.FieldTheory.FunctionField.PlaneCurve.ConstantField

/-!
# Appendix E. The polynomial phase on a nonlinear component

For a component of degree d ≥ 2 and a phase H(X₀) of degree at most k,
the sum of pole orders weighted by residue degrees is at most kd.
Apply the Artin–Schreier bound to H(X₀) on the function field, then
compare rational places with the affine points as in PlaneCurveBridge.
-/
open scoped IntermediateField
namespace MvPolynomial

set_option maxHeartbeats 1000000 in
private lemma phaseSum_of_functionField {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K]
    (hK : TauCeti.IsFunctionField (ZMod p) K) (hex : IsIntegrallyClosedIn (ZMod p) K)
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf_irr : Irreducible f)
    (hd2 : 2 ≤ f.totalDegree) (hdp : f.totalDegree < p)
    (ι : MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] K)
    (hker : ∀ h, ι h = 0 ↔ f ∣ h)
    (hfrac : ∀ z : K, ∃ h₁ h₂ : MvPolynomial (Fin 2) (ZMod p), ι h₂ ≠ 0 ∧ z = ι h₁ / ι h₂)
    (hgenus : TauCeti.genus (ZMod p) K ≤ (f.totalDegree - 1) * (f.totalDegree - 2) / 2)
    (hx₀_trans : Transcendental (ZMod p) (ι (X 0)))
    (hx₁_trans : Transcendental (ZMod p) (ι (X 1)))
    (hfd_x₀ : FiniteDimensional (ZMod p)⟮ι (X 0)⟯ K)
    (hdeg_x₀ : Module.finrank (ZMod p)⟮ι (X 0)⟯ K ≤ f.totalDegree)
    (hdeg_x₁ : Module.finrank (ZMod p)⟮ι (X 1)⟯ K ≤ f.totalDegree)
    {k : ℕ} (hk : f.totalDegree ≤ k) (hkbig : 4*k^2 < p)
    (H : Polynomial (ZMod p)) (hpos : 1 ≤ H.natDegree) (hdeg : H.natDegree ≤ k) :
    ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f, (ZMod.stdAddChar (H.eval (x 0)) : ℂ)‖ ≤
      (5 / 2 : ℝ) * (k:ℝ) * f.totalDegree * Real.sqrt p := by
  classical
  set d : ℕ := f.totalDegree
  let x₀ : K := ι (X 0)
  let x₁ : K := ι (X 1)
  have hx₀_ne : x₀ ≠ 0 := hx₀_trans.ne_zero
  have hx₁_ne : x₁ ≠ 0 := hx₁_trans.ne_zero
  -- Set up the pole divisor `S` of `x₀` and apply the Bombieri--Weil Artin--Schreier bound.
  let u₀ : Kˣ := Units.mk0 x₀ hx₀_ne
  let S : Finset (TauCeti.Place (ZMod p) K) := (TauCeti.Divisor.poles hK u₀).support
  let m : TauCeti.Place (ZMod p) K → ℕ := fun P ↦ (-P.ord x₀).toNat
  have hdeg_poles_x₀ : TauCeti.Divisor.degree (TauCeti.Divisor.poles hK u₀) =
      (Module.finrank (ZMod p)⟮x₀⟯ K : ℤ) :=
    TauCeti.Divisor.degree_poles hK u₀ hx₀_trans
  have hord : ∀ P ∈ S, P.ord x₀ = -(m P : ℤ) := fun P hP ↦ by
    have hlt : P.ord x₀ < 0 := (TauCeti.Divisor.mem_support_poles_iff hK).mp hP
    have hcast : ((m P : ℕ) : ℤ) = -P.ord x₀ := Int.toNat_of_nonneg (by omega)
    omega
  have hsum_mp : ∑ P ∈ S, m P * P.degree = Module.finrank (ZMod p)⟮x₀⟯ K := by
    have hcast : ((∑ P ∈ S, m P * P.degree : ℕ) : ℤ) =
        (Module.finrank (ZMod p)⟮x₀⟯ K : ℤ) := by
      rw [← hdeg_poles_x₀, TauCeti.Divisor.degree_apply, Nat.cast_sum]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      change ((m P * P.degree : ℕ) : ℤ) =
        (TauCeti.Divisor.poles hK u₀).coeff P * (P.degree : ℤ)
      rw [TauCeti.Divisor.coeff_poles, Units.val_mk0, hord P hP, neg_neg,
        max_eq_left (Int.natCast_nonneg (m P)), Nat.cast_mul]
    exact_mod_cast hcast
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hsum_mp
    rw [hemp, Finset.sum_empty] at h0
    have hpos : 0 < Module.finrank (ZMod p)⟮x₀⟯ K := Module.finrank_pos
    omega
  have hprime : ∀ P ∈ S, ¬ p ∣ m P := fun P hP ↦ by
    have hlt : P.ord x₀ < 0 := (TauCeti.Divisor.mem_support_poles_iff hK).mp hP
    have hm_pos : 0 < m P := by
      have hcast : ((m P : ℕ) : ℤ) = -P.ord x₀ := Int.toNat_of_nonneg (by omega)
      omega
    have _ : FiniteDimensional (ZMod p) P.ResidueField := P.finiteDimensional_residueField hK
    have hPdeg : 1 ≤ P.degree := P.one_le_degree
    have hm_le : m P ≤ d := by
      calc m P = m P * 1 := (mul_one _).symm
        _ ≤ m P * P.degree := Nat.mul_le_mul_left _ hPdeg
        _ ≤ ∑ Q ∈ S, m Q * Q.degree :=
          Finset.single_le_sum (f := fun Q ↦ m Q * Q.degree) (fun _ _ ↦ Nat.zero_le _) hP
        _ = Module.finrank (ZMod p)⟮x₀⟯ K := hsum_mp
        _ ≤ d := hdeg_x₀
    exact Nat.not_dvd_of_pos_of_lt hm_pos (lt_of_le_of_lt hm_le hdp)
  have hreg : ∀ P : TauCeti.Place (ZMod p) K, P ∉ S → x₀ ∈ P.integers := fun P hP ↦ by
    rw [P.mem_integers_iff_ord_nonneg]
    have hnot := (TauCeti.Divisor.mem_support_poles_iff hK).not.mp hP
    simpa [u₀] using not_lt.mp hnot
  let U : Finset (TauCeti.Place (ZMod p) K) :=
    (TauCeti.finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S)
  have h2g : 2 * (TauCeti.genus (ZMod p) K : ℤ) ≤ ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
    have hnat : 2 * TauCeti.genus (ZMod p) K ≤ (d - 1) * (d - 2) :=
      (Nat.mul_le_mul_left 2 hgenus).trans (Nat.mul_div_le _ 2)
    have hcast : (2 * TauCeti.genus (ZMod p) K : ℤ) ≤ (((d - 1) * (d - 2) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    have hsub1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    have hsub2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
    push_cast at hcast
    rw [hsub1, hsub2] at hcast
    exact hcast

  -- Polynomial evaluation multiplies the order at every pole.
  let M (P : TauCeti.Place (ZMod p) K) := H.natDegree * m P
  have hH : H ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hpos; omega
  have hordH : ∀ P ∈ S, P.ord (Polynomial.aeval x₀ H) = -(M P : ℤ) := by
    intro P hP
    have hlt : P.ord x₀ < 0 := (TauCeti.Divisor.mem_support_poles_iff hK).mp hP
    rw [TauCeti.ord_phase P H hH hlt, hord P hP]
    simp [M]
  have hprimeH : ∀ P ∈ S, ¬ p ∣ M P := by
    intro P hP
    have hp := Fact.out (p := Nat.Prime p)
    have hsmall : H.natDegree < p := by nlinarith
    exact fun hd => (hp.dvd_mul.mp hd).elim
      (Nat.not_dvd_of_pos_of_lt hpos hsmall) (hprime P hP)
  have hregH : ∀ P : TauCeti.Place (ZMod p) K, P ∉ S →
      Polynomial.aeval x₀ H ∈ P.integers :=
    fun P hP => TauCeti.phase_integral P H (hreg P hP)
  have hweil_raw := TauCeti.norm_sum_stdAddChar_placeTraceEval_le
    hK hex S M hS_ne hordH hprimeH hregH
  have hdeg_bound : (2 * (TauCeti.genus (ZMod p) K : ℤ) - 2 +
      ∑ P ∈ S, ((M P : ℤ) + 1) * (P.degree : ℤ)) ≤ 2 * (k:ℤ) * d := by
    have hcond : ∑ P ∈ S, ((M P : ℤ) + 1) * (P.degree : ℤ) ≤
        ((k:ℤ)+1) * d := by
      calc
        _ ≤ ∑ P ∈ S, (((k:ℤ)+1) * m P) * (P.degree : ℤ) := by
          refine Finset.sum_le_sum fun P hP ↦ ?_
          have hlt : P.ord x₀ < 0 := (TauCeti.Divisor.mem_support_poles_iff hK).mp hP
          have hm1 : (1 : ℤ) ≤ (m P : ℤ) := by
            have hcast : (m P : ℤ) = -P.ord x₀ := Int.toNat_of_nonneg (by omega)
            omega
          apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
          unfold M
          rw [Nat.cast_mul, add_mul, one_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hdeg)
            (Int.natCast_nonneg _)) hm1
        _ = ((k:ℤ)+1) * ((∑ P ∈ S, m P * P.degree : ℕ) : ℤ) := by
          rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ ↦ by push_cast; ring
        _ ≤ _ := by
          rw [hsum_mp]
          exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hdeg_x₀) (by positivity)
    have hdk : (d:ℤ) ≤ k := Int.ofNat_le.mpr hk
    nlinarith only [h2g, hcond, mul_le_mul_of_nonneg_right hdk (Int.natCast_nonneg d),
      Int.natCast_nonneg d]
  have hweil : ‖∑ P ∈ U, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ)‖ ≤
      2 * (k:ℝ) * d * Real.sqrt p := by
    have he : (∑ P ∈ U, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ)) =
        ∑ P ∈ U, (ZMod.stdAddChar (TauCeti.placeTraceEval P (Polynomial.aeval x₀ H)) : ℂ) := by
      apply Finset.sum_congr rfl
      intro P hP
      obtain ⟨hu,hps⟩ := Finset.mem_filter.mp hP
      rw [TauCeti.phase_trace P H (Set.Finite.mem_toFinset _ |>.mp hu) (hreg _ hps)]
    rw [he]
    refine hweil_raw.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg p))
    exact_mod_cast hdeg_bound
  -- Compare `∑_{P ∈ U}` with `∑_{z ∈ V(f)}` via the smooth-point-to-rational-place bijection.
  let V_f : Finset (Fin 2 → ZMod p) := affineHypersurfaceZeroFinset (ZMod p) f
  let V_sing : Finset (Fin 2 → ZMod p) :=
    V_f.filter fun z ↦ eval z (pderiv 0 f) = 0 ∧ eval z (pderiv 1 f) = 0
  let V_sm : Finset (Fin 2 → ZMod p) :=
    V_f.filter fun z ↦ ¬ (eval z (pderiv 0 f) = 0 ∧ eval z (pderiv 1 f) = 0)
  have hVsing_card : V_sing.card ≤ d * (d - 1) := by
    obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero_of_lt_char (by omega) hdp
    have hbez := Irreducible.natCard_singularAffineZeros_le (ZMod p) hf_irr (by omega) hi₀
    have hcard_eq : V_sing.card =
        Nat.card {z : Fin 2 → ZMod p // aeval z f = 0 ∧ ∀ j : Fin 2, aeval z (pderiv j f) = 0} := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
      simp only [V_sing, V_f, Finset.mem_filter, mem_affineHypersurfaceZeroFinset_iff,
        aeval_eq_eval]
      constructor
      · rintro ⟨hf0, h0, h1⟩
        exact ⟨hf0, fun j ↦ by rcases fin2_eq_zero_or_one j with rfl | rfl <;> assumption⟩
      · rintro ⟨hf0, hall⟩
        exact ⟨hf0, hall 0, hall 1⟩
    rw [hcard_eq]; exact hbez
  -- Map each smooth point `z ∈ V_sm` to its unique rational place `placeOf z ∈ U`.
  have hsm_ex : ∀ z : Fin 2 → ZMod p, z ∈ V_sm →
      ∃! P : TauCeti.Place (ZMod p) K,
        x₀ ∈ P.integers ∧ x₁ ∈ P.integers ∧
        P.valuation (x₀ - algebraMap (ZMod p) K (z 0)) < 1 ∧
        P.valuation (x₁ - algebraMap (ZMod p) K (z 1)) < 1 ∧
        P.degree = 1 ∧
        TauCeti.placeTraceEval P x₀ = z 0 ∧
        TauCeti.placeTraceEval P x₁ = z 1 := fun z hz ↦ by
    obtain ⟨hzf, hzsm⟩ := Finset.mem_filter.mp hz
    rw [mem_affineHypersurfaceZeroFinset_iff] at hzf
    have hor : eval z (pderiv 0 f) ≠ 0 ∨ eval z (pderiv 1 f) ≠ 0 := by
      by_contra h; push Not at h; exact hzsm h
    exact existsUnique_place_of_smooth_point hK hf_irr ι hker hfrac hzf hor
  let placeOf : (Fin 2 → ZMod p) → TauCeti.Place (ZMod p) K := fun z ↦
    if hz : z ∈ V_sm then (hsm_ex z hz).choose else hS_ne.choose
  have hplaceOf_spec : ∀ z (hz : z ∈ V_sm),
      x₀ ∈ (placeOf z).integers ∧ x₁ ∈ (placeOf z).integers ∧
      (placeOf z).valuation (x₀ - algebraMap (ZMod p) K (z 0)) < 1 ∧
      (placeOf z).valuation (x₁ - algebraMap (ZMod p) K (z 1)) < 1 ∧
      (placeOf z).degree = 1 ∧
      TauCeti.placeTraceEval (placeOf z) x₀ = z 0 ∧
      TauCeti.placeTraceEval (placeOf z) x₁ = z 1 := fun z hz ↦ by
    dsimp only [placeOf]; simp only [hz, ↓reduceDIte]; exact (hsm_ex z hz).choose_spec.1
  let U_sm : Finset (TauCeti.Place (ZMod p) K) := V_sm.image placeOf
  have hUsm_sub : U_sm ⊆ U := by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hx0, -, -, -, hdeg1, -, -⟩ := hplaceOf_spec z hz
    simp only [U, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨hdeg1, fun hPS ↦ ?_⟩
    have hlt := (TauCeti.Divisor.mem_support_poles_iff hK).mp hPS
    have hge := (placeOf z).mem_integers_iff_ord_nonneg.mp hx0
    simp only [u₀, Units.val_mk0] at hlt
    omega
  have hplaceOf_inj : Set.InjOn placeOf (V_sm : Set (Fin 2 → ZMod p)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨-, -, -, -, -, h01, h11⟩ := hplaceOf_spec z₁ hz₁
    obtain ⟨-, -, -, -, -, h02, h12⟩ := hplaceOf_spec z₂ hz₂
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [← h01, heq, h02]
    · rw [← h11, heq, h12]
  have hsum_sm : ∑ P ∈ U_sm, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ) =
      ∑ z ∈ V_sm, (ZMod.stdAddChar (H.eval (z 0)) : ℂ) := by
    rw [Finset.sum_image hplaceOf_inj]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [(hplaceOf_spec z hz).2.2.2.2.2.1]
  -- Bound the extra places `U \ U_sm` (poles of `x₁` plus places above `V_sing`).
  let U_pole : Finset (TauCeti.Place (ZMod p) K) := (U \ U_sm).filter fun P ↦ x₁ ∉ P.integers
  let U_sing : Finset (TauCeti.Place (ZMod p) K) := (U \ U_sm).filter fun P ↦ x₁ ∈ P.integers
  have hUpole_card : U_pole.card ≤ d := by
    let u₁ : Kˣ := Units.mk0 x₁ hx₁_ne
    have hsub : U_pole ⊆ (TauCeti.Divisor.poles hK u₁).support := fun P hP ↦ by
      have hx1 : x₁ ∉ P.integers := (Finset.mem_filter.mp hP).2
      rw [TauCeti.Divisor.mem_support_poles_iff hK, Units.val_mk0]
      exact not_le.mp (fun h ↦ hx1 (P.mem_integers_iff_ord_nonneg.mpr h))
    have hcard_le : (U_pole.card : ℤ) ≤ (d : ℤ) := by
      calc (U_pole.card : ℤ) ≤ ((TauCeti.Divisor.poles hK u₁).support.card : ℤ) :=
            Int.ofNat_le.mpr (Finset.card_le_card hsub)
        _ ≤ TauCeti.Divisor.degree (TauCeti.Divisor.poles hK u₁) :=
            card_support_le_degree_of_nonneg hK (TauCeti.Divisor.poles_nonneg hK u₁)
        _ = (Module.finrank (ZMod p)⟮x₁⟯ K : ℤ) :=
            TauCeti.Divisor.degree_poles hK u₁ hx₁_trans
        _ ≤ (d : ℤ) := Int.ofNat_le.mpr hdeg_x₁
    exact_mod_cast hcard_le
  have hUsing_card : U_sing.card ≤ V_sing.card * d := by
    let ptOf : TauCeti.Place (ZMod p) K → (Fin 2 → ZMod p) :=
      fun P ↦ ![TauCeti.placeTraceEval P x₀, TauCeti.placeTraceEval P x₁]
    have hmaps : ∀ P ∈ U_sing, ptOf P ∈ V_sing := fun P hP ↦ by
      obtain ⟨hdiff, hx1_int⟩ := Finset.mem_filter.mp hP
      obtain ⟨hPU, hP_not_sm⟩ := Finset.mem_sdiff.mp hdiff
      obtain ⟨hPdeg, hP_notS⟩ := Finset.mem_filter.mp hPU
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hPdeg
      have hx0_int : x₀ ∈ P.integers := hreg P hP_notS
      have hv0 : P.valuation (x₀ - algebraMap (ZMod p) K (ptOf P 0)) < 1 :=
        valuation_sub_placeTraceEval_lt_one hPdeg hx0_int
      have hv1 : P.valuation (x₁ - algebraMap (ZMod p) K (ptOf P 1)) < 1 :=
        valuation_sub_placeTraceEval_lt_one hPdeg hx1_int
      have hres0 : IsLocalRing.residue P.integers ⟨x₀, hx0_int⟩ =
          algebraMap (ZMod p) P.ResidueField (ptOf P 0) :=
        residue_eq_algebraMap_of_valuation_sub_lt_one hx0_int hv0
      have hres1 : IsLocalRing.residue P.integers ⟨x₁, hx1_int⟩ =
          algebraMap (ZMod p) P.ResidueField (ptOf P 1) :=
        residue_eq_algebraMap_of_valuation_sub_lt_one hx1_int hv1
      obtain ⟨hf_int, hres_f⟩ :=
        residue_eval_of_place_integers ι (ptOf P) hx0_int hx1_int hres0 hres1 f
      have hf_zero : eval (ptOf P) f = 0 := by
        apply (algebraMap (ZMod p) P.ResidueField).injective
        rw [← hres_f, map_zero]
        have hf0 : (⟨ι f, hf_int⟩ : P.integers) = 0 := Subtype.ext ((hker f).mpr dvd_rfl)
        rw [hf0, map_zero]
      have hmem_Vf : ptOf P ∈ V_f := (mem_affineHypersurfaceZeroFinset_iff f _).mpr hf_zero
      refine Finset.mem_filter.mpr ⟨hmem_Vf, ?_⟩
      by_contra hnot_sing
      have hmem_Vsm : ptOf P ∈ V_sm := Finset.mem_filter.mpr ⟨hmem_Vf, hnot_sing⟩
      have hP_eq : P = placeOf (ptOf P) := by
        have huniq := (hsm_ex (ptOf P) hmem_Vsm).choose_spec.2
        have h1 : P = (hsm_ex (ptOf P) hmem_Vsm).choose :=
          huniq P ⟨hx0_int, hx1_int, hv0, hv1, hPdeg, rfl, rfl⟩
        dsimp only [placeOf]; simp only [hmem_Vsm, ↓reduceDIte]; exact h1
      exact hP_not_sm (Finset.mem_image.mpr ⟨ptOf P, hmem_Vsm, hP_eq.symm⟩)
    have hfib : ∀ z ∈ V_sing, (U_sing.filter fun P ↦ ptOf P = z).card ≤ d := fun z _ ↦ by
      let y : K := x₀ - algebraMap (ZMod p) K (z 0)
      have hy_trans : Transcendental (ZMod p) y := fun halg ↦ by
        have hx0_alg : IsAlgebraic (ZMod p) x₀ := by
          have : x₀ = y + algebraMap (ZMod p) K (z 0) := by simp [y]
          rw [this]
          exact halg.add (isAlgebraic_algebraMap (z 0))
        exact hx₀_trans hx0_alg
      have hy_ne : y ≠ 0 := hy_trans.ne_zero
      have hadj_eq : (ZMod p)⟮y⟯ = (ZMod p)⟮x₀⟯ := by
        refine le_antisymm ?_ ?_
        · rw [IntermediateField.adjoin_simple_le_iff]
          exact sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (algebraMap_mem _ _)
        · rw [IntermediateField.adjoin_simple_le_iff]
          have : x₀ = y + algebraMap (ZMod p) K (z 0) := by simp [y]
          rw [this]
          exact add_mem (IntermediateField.mem_adjoin_simple_self _ _) (algebraMap_mem _ _)
      let uy : Kˣ := Units.mk0 y hy_ne
      have hsub : U_sing.filter (fun P ↦ ptOf P = z) ⊆ (TauCeti.Divisor.zeros hK uy).support := by
        intro P hP
        obtain ⟨hPU, hpt⟩ := Finset.mem_filter.mp hP
        obtain ⟨hdiff, -⟩ := Finset.mem_filter.mp hPU
        obtain ⟨hPU', -⟩ := Finset.mem_sdiff.mp hdiff
        obtain ⟨hPdeg, hP_notS⟩ := Finset.mem_filter.mp hPU'
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hPdeg
        have htr0 : TauCeti.placeTraceEval P x₀ = z 0 := congrArg (fun v ↦ v 0) hpt
        have hv : P.valuation y < 1 := by
          simpa only [y, ← htr0] using valuation_sub_placeTraceEval_lt_one hPdeg (hreg P hP_notS)
        rw [TauCeti.Divisor.mem_support_zeros_iff hK, Units.val_mk0]
        exact (P.valuation_lt_one_iff_ord_pos hy_ne).mp hv
      have hle : ((U_sing.filter fun P ↦ ptOf P = z).card : ℤ) ≤ (d : ℤ) := by
        calc ((U_sing.filter fun P ↦ ptOf P = z).card : ℤ)
            ≤ ((TauCeti.Divisor.zeros hK uy).support.card : ℤ) :=
              Int.ofNat_le.mpr (Finset.card_le_card hsub)
          _ ≤ TauCeti.Divisor.degree (TauCeti.Divisor.zeros hK uy) :=
              card_support_le_degree_of_nonneg hK (TauCeti.Divisor.zeros_nonneg hK uy)
          _ = (Module.finrank (ZMod p)⟮y⟯ K : ℤ) :=
              TauCeti.Divisor.degree_zeros hK uy hy_trans
          _ = (Module.finrank (ZMod p)⟮x₀⟯ K : ℤ) := by rw [hadj_eq]
          _ ≤ (d : ℤ) := Int.ofNat_le.mpr hdeg_x₀
      exact_mod_cast hle
    calc U_sing.card = ∑ z ∈ V_sing, (U_sing.filter fun P ↦ ptOf P = z).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _z ∈ V_sing, d := Finset.sum_le_sum hfib
      _ = V_sing.card * d := by simp
  have hUextra_card : (U \ U_sm).card ≤ U_pole.card + U_sing.card := by
    dsimp only [U_pole, U_sing]
    rw [add_comm, Finset.card_filter_add_card_filter_not]
  have hdiscr_nat : V_sing.card + (U \ U_sm).card ≤ d ^ 3 := by
    have h1 : V_sing.card + (U \ U_sm).card ≤ V_sing.card + d + V_sing.card * d := by omega
    have h2 : V_sing.card + d + V_sing.card * d ≤ d * (d - 1) + d + d * (d - 1) * d := by
      have hmul : V_sing.card * d ≤ d * (d - 1) * d := Nat.mul_le_mul_right d hVsing_card
      omega
    have h3 : d * (d - 1) + d + d * (d - 1) * d = d ^ 3 := by
      zify [show 1 ≤ d by omega]
      ring
    omega
  have hdiscr_real : (V_sing.card : ℝ) + ((U \ U_sm).card : ℝ) ≤ (d : ℝ) ^ 3 := by
    exact_mod_cast hdiscr_nat
  have hp : 4*d^2 < p := lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hk 2)) hkbig
  have hVf_split : ∑ z ∈ V_f, (ZMod.stdAddChar (H.eval (z 0)) : ℂ) =
      ∑ z ∈ V_sm, (ZMod.stdAddChar (H.eval (z 0)) : ℂ) + ∑ z ∈ V_sing, (ZMod.stdAddChar (H.eval (z 0)) : ℂ) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not V_f _ _).symm
  have hU_split : ∑ P ∈ U, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ) =
      ∑ P ∈ U_sm, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ) +
      ∑ P ∈ U \ U_sm, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ) :=
    (Finset.sum_sdiff hUsm_sub).symm.trans (add_comm _ _)
  have hdiff_eq : ∑ z ∈ V_f, (ZMod.stdAddChar (H.eval (z 0)) : ℂ) -
        ∑ P ∈ U, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ) =
      ∑ z ∈ V_sing, (ZMod.stdAddChar (H.eval (z 0)) : ℂ) -
        ∑ P ∈ U \ U_sm, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ) := by
    rw [hVf_split, hU_split, hsum_sm]; ring
  have hnorm_diff : ‖∑ z ∈ V_f, (ZMod.stdAddChar (H.eval (z 0)) : ℂ) -
      ∑ P ∈ U, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ)‖ ≤ (d : ℝ) ^ 3 := by
    rw [hdiff_eq]
    have h1 : ‖∑ z ∈ V_sing, (ZMod.stdAddChar (H.eval (z 0)) : ℂ)‖ ≤ (V_sing.card : ℝ) := by
      calc ‖∑ z ∈ V_sing, (ZMod.stdAddChar (H.eval (z 0)) : ℂ)‖
          ≤ ∑ z ∈ V_sing, ‖(ZMod.stdAddChar (H.eval (z 0)) : ℂ)‖ := norm_sum_le _ _
        _ = ∑ _z ∈ V_sing, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ Circle.norm_coe _
        _ = (V_sing.card : ℝ) := by simp
    have h2 : ‖∑ P ∈ U \ U_sm, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ)‖ ≤
        ((U \ U_sm).card : ℝ) := by
      calc ‖∑ P ∈ U \ U_sm, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ)‖
          ≤ ∑ P ∈ U \ U_sm, ‖(ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ)‖ :=
            norm_sum_le _ _
        _ = ∑ _P ∈ U \ U_sm, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ Circle.norm_coe _
        _ = ((U \ U_sm).card : ℝ) := by simp
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans hdiscr_real)
  have h2d_lt_sqrt : 2 * (d : ℝ) ≤ Real.sqrt p := by
    have hsq : (2 * (d : ℝ)) ^ 2 ≤ (p : ℝ) := by
      have : (4 * d ^ 2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.le
      linarith
    exact (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt hsq)
  have hd3_le : (d : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * (d : ℝ) ^ 2 * Real.sqrt p := by
    nlinarith [sq_nonneg (d : ℝ)]
  have htri : ‖∑ z ∈ V_f, (ZMod.stdAddChar (H.eval (z 0)) : ℂ)‖ ≤
      ‖∑ P ∈ U, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ)‖ +
      ‖∑ z ∈ V_f, (ZMod.stdAddChar (H.eval (z 0)) : ℂ) -
        ∑ P ∈ U, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ)‖ := by
    simpa [add_sub_cancel] using
      norm_add_le (∑ P ∈ U, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ))
        (∑ z ∈ V_f, (ZMod.stdAddChar (H.eval (z 0)) : ℂ) -
          ∑ P ∈ U, (ZMod.stdAddChar (H.eval (TauCeti.placeTraceEval P x₀)) : ℂ))

  have hdk : (d:ℝ) ≤ k := Nat.cast_le.mpr hk
  have hx : (d:ℝ)^2 * Real.sqrt p ≤ k * (d:ℝ) * Real.sqrt p :=
    mul_le_mul_of_nonneg_right (by rw [sq]; gcongr) (Real.sqrt_nonneg _)
  linarith only [htri, hweil, hnorm_diff, hd3_le, hx]

set_option maxHeartbeats 600000 in
/-- Bombieri's bound with the phase H(x₀) on a nonlinear component.
Here both degrees are bounded by k. -/
public theorem norm_sum_phase_of_isAbsolutelyIrreducible {p k : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf_abs : f.IsAbsolutelyIrreducible)
    (hd2 : 2 ≤ f.totalDegree)
    (hk : f.totalDegree ≤ k) (hkbig : 4*k^2 < p)
    (H : Polynomial (ZMod p)) (hpos : 1 ≤ H.natDegree) (hdeg : H.natDegree ≤ k) :
    ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f, (ZMod.stdAddChar (H.eval (x 0)) : ℂ)‖ ≤
      (5 / 2 : ℝ) * (k:ℝ) * f.totalDegree * Real.sqrt p := by
  have hdp : f.totalDegree < p := by nlinarith
  classical
  set d : ℕ := f.totalDegree
  have hf_irr : Irreducible f := hf_abs.irreducible
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  let L := AlgebraicClosure (ZMod p)
  have hf_bar : Irreducible (f.map (algebraMap (ZMod p) L)) :=
    (isAbsolutelyIrreducible_iff_of_isAlgClosed L).mp hf_abs
  have hf_bar_deg : (f.map (algebraMap (ZMod p) L)).totalDegree = d := by
    rw [totalDegree_map_algebraMap]
  -- Construct the function field `K = Frac((ZMod p)[X₀, X₁] / (f))`.
  have _ : (Ideal.span ({f} : Set (MvPolynomial (Fin 2) (ZMod p)))).IsPrime :=
    (Ideal.span_singleton_prime hf_ne).mpr hf_irr.prime
  let A := MvPolynomial (Fin 2) (ZMod p) ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin 2) (ZMod p)))
  have _ : IsDomain A := Ideal.Quotient.isDomain _
  let K := FractionRing A
  let ι : MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] K :=
    (IsScalarTower.toAlgHom (ZMod p) A K).comp (Ideal.Quotient.mkₐ (ZMod p) _)
  let x₀ : K := ι (X 0)
  let x₁ : K := ι (X 1)
  have hker : ∀ h, ι h = 0 ↔ f ∣ h := fun h ↦ by
    change algebraMap A K (Ideal.Quotient.mk _ h) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A K), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  have haeval_eq : ∀ h, aeval ![x₀, x₁] h = ι h := fun h ↦ by
    have hcomp : aeval ![x₀, x₁] = ι := by
      apply algHom_ext
      intro i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [x₀, x₁]
    exact congrArg (fun φ ↦ φ h) hcomp
  have hf_aeval : aeval ![x₀, x₁] f = 0 := by
    rw [haeval_eq, (hker f).mpr dvd_rfl]
  have hfrac : ∀ z : K, ∃ h₁ h₂ : MvPolynomial (Fin 2) (ZMod p), ι h₂ ≠ 0 ∧ z = ι h₁ / ι h₂ := by
    intro z
    obtain ⟨a, b, hb, hz⟩ := IsFractionRing.div_surjective (A := A) z
    obtain ⟨h₁, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨h₂, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb_ne : Ideal.Quotient.mk _ h₂ ≠ (0 : A) := nonZeroDivisors.ne_zero hb
    refine ⟨h₁, h₂, ?_, hz.symm⟩
    change algebraMap A K (Ideal.Quotient.mk _ h₂) ≠ 0
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb_ne
  have hgen : (ZMod p)⟮x₀, x₁⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨h₁, h₂, -, rfl⟩ := hfrac z
    have hmem : ∀ h : MvPolynomial (Fin 2) (ZMod p), ι h ∈ (ZMod p)⟮x₀, x₁⟯ := fun h ↦ by
      rw [← haeval_eq]
      induction h using MvPolynomial.induction_on with
      | C c => simp
      | add g₁ g₂ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
      | mul_X g i ih =>
        rw [map_mul, aeval_X]
        refine mul_mem ih ?_
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · exact IntermediateField.subset_adjoin _ _ (by simp)
        · exact IntermediateField.subset_adjoin _ _ (by simp)
    exact div_mem (hmem h₁) (hmem h₂)
  -- Both coordinate functions `x₀` and `x₁` are transcendental over `ZMod p`.
  have htrans : ∀ i : Fin 2, Transcendental (ZMod p) (ι (X i)) := fun i halg ↦ by
    obtain ⟨q, hq0, hq_ev⟩ := halg
    have hmv : ι (Polynomial.aeval (X i : MvPolynomial (Fin 2) (ZMod p)) q) = 0 := by
      have hcomp := Polynomial.aeval_algHom_apply ι (X i : MvPolynomial (Fin 2) (ZMod p)) q
      rw [← hcomp, hq_ev]
    have hdvd : f ∣ Polynomial.aeval (X i : MvPolynomial (Fin 2) (ZMod p)) q := (hker _).mp hmv
    have hdvd_L : f.map (algebraMap (ZMod p) L) ∣
        Polynomial.aeval (X i : MvPolynomial (Fin 2) L) (q.map (algebraMap (ZMod p) L)) := by
      obtain ⟨w, hw⟩ := hdvd
      refine ⟨w.map (algebraMap (ZMod p) L), ?_⟩
      have hmap := congrArg (MvPolynomial.map (algebraMap (ZMod p) L)) hw
      rw [map_mul] at hmap
      rw [← hmap, Polynomial.aeval_map_algebraMap]
      have heq : (MvPolynomial.mapAlgHom (Algebra.ofId (ZMod p) L))
          (Polynomial.aeval (X i : MvPolynomial (Fin 2) (ZMod p)) q) =
          Polynomial.aeval (X i : MvPolynomial (Fin 2) L) q := by
        rw [← Polynomial.aeval_algHom_apply]
        simp
      exact heq.symm
    have hqL_ne : q.map (algebraMap (ZMod p) L) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) L).injective).mpr hq0
    exact not_dvd_aeval_X_of_irreducible_deg_ge_two hf_bar (hf_bar_deg.symm ▸ hd2) i _ hqL_ne hdvd_L
  have hx₀_trans : Transcendental (ZMod p) x₀ := htrans 0
  have hx₁_trans : Transcendental (ZMod p) x₁ := htrans 1
  -- Function field structure, exact constants, genus bound, and extension degrees.
  have hK : TauCeti.IsFunctionField (ZMod p) K :=
    TauCeti.isFunctionField_of_aeval_eq_zero hf_ne hx₀_trans hgen hf_aeval
  have _ : IsDomain (TensorProduct (ZMod p) K L) :=
    TauCeti.isDomain_tensorProduct_of_irreducible_map L hf_bar hx₀_trans hgen hf_aeval
  have hex : IsIntegrallyClosedIn (ZMod p) K :=
    TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
      (TauCeti.algebraicClosure_eq_bot_of_isDomain_tensorProduct L)
  have hgenus : TauCeti.genus (ZMod p) K ≤ (d - 1) * (d - 2) / 2 :=
    TauCeti.genus_le_totalDegree_sub_one_mul_totalDegree_sub_two_div_two hK hex hgen hf_ne hf_aeval
  obtain ⟨hfd_x₀, hdeg_x₀⟩ :=
    finiteDimensional_and_finrank_adjoin_le_totalDegree hf_ne hx₀_trans hgen hf_aeval
  have hdeg_x₁ : Module.finrank (ZMod p)⟮x₁⟯ K ≤ d := by
    let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let f_sw : MvPolynomial (Fin 2) (ZMod p) := rename sw f
    have hfsw_ne : f_sw ≠ 0 :=
      fun h0 ↦ hf_ne (rename_injective sw sw.injective (by simpa [f_sw] using h0))
    have hfsw_deg : f_sw.totalDegree = d := totalDegree_renameEquiv sw f
    have hgen_sw : (ZMod p)⟮x₁, x₀⟯ = ⊤ := by rwa [Set.pair_comm]
    have hfsw_ev : aeval ![x₁, x₀] f_sw = 0 := by
      dsimp only [f_sw]
      rw [aeval_rename]
      convert hf_aeval using 2
      ext i; rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [sw]
    simpa only [hfsw_deg] using
      (finiteDimensional_and_finrank_adjoin_le_totalDegree hfsw_ne hx₁_trans hgen_sw hfsw_ev).2
  exact phaseSum_of_functionField hK hex hf_irr hd2 hdp ι hker hfrac hgenus
    hx₀_trans hx₁_trans hfd_x₀ hdeg_x₀ hdeg_x₁ hk hkbig H hpos hdeg

end MvPolynomial
