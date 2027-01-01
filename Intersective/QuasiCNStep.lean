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
The prime-power step comes from Papers.arxiv_2107_14536.VinogradovCompleteSum.
We use the local primitive polynomial lemmas and give the induction the
base case as a separate argument. The prime estimate will be proved by
the elementary method of moments in this project.
-/
import Intersective.QuasiCNPrimitive
import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Int.ModEq

/-! # From a prime estimate to the complete sum at each prime power -/
noncomputable section
open Polynomial
namespace Intersective.CN

lemma stdExp_int_div_eq_of_dvd {q : ℕ} (hq : 1 ≤ q) {m n : ℤ}
    (h : (q : ℤ) ∣ m - n) :
    CircleMethod.stdExp ((m : ℝ) / (q : ℝ)) = CircleMethod.stdExp ((n : ℝ) / (q : ℝ)) := by
  rcases h with ⟨c, hc⟩
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : (m : ℝ) / (q : ℝ) = (n : ℝ) / (q : ℝ) + (c : ℝ) := by
    have hmc : (m : ℝ) = (n : ℝ) + (q : ℝ) * (c : ℝ) := by
      have h1 : m = n + (q : ℤ) * c := by rw [add_comm]; exact eq_add_of_sub_eq hc
      exact_mod_cast h1
    rw [hmc, add_div, mul_div_cancel_left₀ _ hq0]
  rw [hm, CircleMethod.stdExp_add_intCast]

noncomputable def polyExpSum (q : ℕ) (f : ℤ[X]) : ℂ :=
  ∑ x : Fin q, CircleMethod.stdExp (((f.eval (x.val : ℤ) : ℤ) : ℝ) / (q : ℝ))

lemma eval_sub_dvd_of_dvd {m : ℤ} {x y : ℤ} (hxy : m ∣ x - y) (f : ℤ[X]) :
    m ∣ f.eval x - f.eval y :=
  dvd_trans hxy (Polynomial.sub_dvd_eval_sub x y f)

lemma dvd_iff_of_dvd_sub {d a b : ℤ} (h : d ∣ a - b) : d ∣ a ↔ d ∣ b :=
  ⟨fun ha ↦ by simpa using dvd_sub ha h, fun hb ↦ by simpa using dvd_add h hb⟩

def finMulEquiv {a b : ℕ} (ha : 1 ≤ a) (_hb : 1 ≤ b) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := ⟨p.1.val + a * p.2.val, by
    have h1 : p.1.val + 1 ≤ a := p.1.isLt
    have hmul : a * (p.2.val + 1) ≤ a * b := Nat.mul_le_mul_left a p.2.isLt
    nlinarith⟩
  invFun x := (⟨x.val % a, Nat.mod_lt _ ha⟩, ⟨x.val / a, Nat.div_lt_of_lt_mul x.isLt⟩)
  left_inv p := by
    ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · simp [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt p.1.isLt]
  right_inv x := Fin.ext (Nat.mod_add_div x.val a)

lemma sum_stdExp_linear_prime_pow_eq_zero {p B : ℕ} (hp : p.Prime) (hB : 1 ≤ B) {m : ℤ}
    (hm : ¬ ((p : ℤ) ∣ m)) :
    ∑ z : Fin (p ^ B), CircleMethod.stdExp (((m * (z.val : ℤ) : ℤ) : ℝ) / (p : ℝ)) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 1 ≤ p := hp.one_le
  have hpow : p ^ B = p * p ^ (B - 1) := by
    conv_lhs => rw [show B = 1 + (B - 1) by omega, pow_add, pow_one]
  let e : Fin p × Fin (p ^ (B - 1)) ≃ Fin (p ^ B) :=
    (finMulEquiv hp_pos (Nat.one_le_pow _ _ hp_pos)).trans (finCongr hpow.symm)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun z₁ _ ↦ ?_
  have hterm : ∀ z₀ : Fin p,
      CircleMethod.stdExp (((m * ((e (z₀, z₁)).val : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
        (ZMod.stdAddChar ((m : ZMod p) * (z₀.val : ZMod p)) : ℂ) := by
    intro z₀
    have heval : (e (z₀, z₁)).val = z₀.val + p * z₁.val := rfl
    rw [heval]
    have hdvd : (p : ℤ) ∣ m * ((z₀.val + p * z₁.val : ℕ) : ℤ) - m * (z₀.val : ℤ) := by
      rw [show m * ((z₀.val + p * z₁.val : ℕ) : ℤ) - m * (z₀.val : ℤ) =
          (p : ℤ) * (m * (z₁.val : ℤ)) by push_cast; ring]
      exact dvd_mul_right _ _
    rw [stdExp_int_div_eq_of_dvd hp_pos hdvd, CircleMethod.stdExp_div_eq_stdAddChar]
    push_cast; rfl
  simp_rw [hterm]
  have hm_ne : (m : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have hbij1 : Function.Bijective (fun z₀ : Fin p ↦ (z₀.val : ZMod p)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ ?_, by simp⟩
    have h1 : x.val % p = y.val % p := by simpa [ZMod.natCast_eq_natCast_iff'] using hxy
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h1)
  rw [Fintype.sum_bijective (fun z₀ : Fin p ↦ (z₀.val : ZMod p)) hbij1
    (fun z₀ ↦ (ZMod.stdAddChar ((m : ZMod p) * (z₀.val : ZMod p)) : ℂ))
    (fun z ↦ (ZMod.stdAddChar ((m : ZMod p) * z) : ℂ)) (fun _ ↦ rfl)]
  rw [Fintype.sum_bijective (fun z : ZMod p ↦ (m : ZMod p) * z)
    (mulLeft_bijective₀ _ hm_ne) _ (fun w ↦ (ZMod.stdAddChar w : ℂ)) (fun _ ↦ rfl)]
  exact AddChar.sum_eq_zero_of_ne_one fun htriv_ch ↦ by
    have hch1 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) = (ZMod.stdAddChar (0 : ZMod p) : ℂ) := by
      rw [htriv_ch]; simp
    exact one_ne_zero (ZMod.injective_stdAddChar hch1)

/-- Reduction of `polyExpSum (p ^ l) f` for `l ≥ 2 * t + 2` to roots of the primitive derivative
`g` modulo `p`. -/
lemma polyExpSum_eq_sum_roots_of_ge {p l : ℕ} (hp : p.Prime) {f : ℤ[X]}
    (hd_ne : f.derivative ≠ 0) (hl : 2 * pValPoly p f.derivative + 2 ≤ l) :
    polyExpSum (p ^ l) f =
      ∑ u ∈ (Finset.univ : Finset (Fin p)).filter
          (fun u ↦ (p : ℤ) ∣ (pPrimPart p f.derivative).eval (u.val : ℤ)),
        ∑ w : Fin (p ^ (l - 1)),
          CircleMethod.stdExp (((f.eval ((u.val : ℤ) + (p : ℤ) * (w.val : ℤ)) : ℤ) : ℝ) /
            ((p ^ l : ℕ) : ℝ)) := by
  classical
  set t := pValPoly p f.derivative
  set g := pPrimPart p f.derivative
  obtain ⟨hderiv_eq, _, _, _⟩ := pPrimPart_spec hp hd_ne
  have hp1 : 1 ≤ p := hp.one_le
  have hpl1 : 1 ≤ p ^ l := Nat.one_le_pow l p hp1
  let P_pred : ℤ → Prop := fun x ↦ (p : ℤ) ∣ g.eval x
  rw [polyExpSum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (p ^ l) ↦
    P_pred (x.val : ℤ))]
  have hvanish : ∑ x ∈ Finset.univ.filter (fun x : Fin (p ^ l) ↦ ¬ P_pred (x.val : ℤ)),
      CircleMethod.stdExp (((f.eval (x.val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ)) = 0 := by
    let A : ℕ := l - t - 1
    let B : ℕ := t + 1
    have hA1 : 1 ≤ A := by omega
    have hB1 : 1 ≤ B := by omega
    have hAB : A + B = l := by omega
    have hpowAB : p ^ A * p ^ B = p ^ l := by rw [← pow_add, hAB]
    let eAB : Fin (p ^ A) × Fin (p ^ B) ≃ Fin (p ^ l) :=
      (finMulEquiv (Nat.one_le_pow A p hp1) (Nat.one_le_pow B p hp1)).trans (finCongr hpowAB)
    have hpA_split : (p : ℤ) ^ A = (p : ℤ) * (p : ℤ) ^ (A - 1) := by
      conv_lhs => rw [show A = 1 + (A - 1) by omega, pow_add, pow_one]
    have hpred_eq : ∀ y : Fin (p ^ A), ∀ z : Fin (p ^ B),
        P_pred ((eAB (y, z)).val : ℤ) ↔ P_pred (y.val : ℤ) := by
      intro y z
      have hval : (eAB (y, z)).val = y.val + p ^ A * z.val := rfl
      have hdvd_p : (p : ℤ) ∣ ((eAB (y, z)).val : ℤ) - (y.val : ℤ) := by
        rw [hval]
        have hrew : ((y.val + p ^ A * z.val : ℕ) : ℤ) - (y.val : ℤ) =
            (p : ℤ) * ((p : ℤ) ^ (A - 1) * (z.val : ℤ)) := by
          push_cast; rw [hpA_split]; ring
        rw [hrew]
        exact dvd_mul_right _ _
      exact dvd_iff_of_dvd_sub (eval_sub_dvd_of_dvd hdvd_p g)
    rw [Finset.sum_filter, ← Equiv.sum_comp eAB, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp_rw [hpred_eq y]
    by_cases hy : P_pred (y.val : ℤ)
    · simp [hy]
    · simp only [hy, not_false_eq_true, ↓reduceIte]
      have htaylor : ∀ z : Fin (p ^ B),
          CircleMethod.stdExp (((f.eval ((eAB (y, z)).val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ)) =
            CircleMethod.stdExp (((f.eval (y.val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ)) *
              CircleMethod.stdExp (((g.eval (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
        intro z
        have hval : ((eAB (y, z)).val : ℤ) = (y.val : ℤ) + (p : ℤ) ^ A * (z.val : ℤ) := by
          change ((y.val + p ^ A * z.val : ℕ) : ℤ) = _; push_cast; rfl
        rw [hval]
        have hdvd_l : ((p ^ l : ℕ) : ℤ) ∣
            f.eval ((y.val : ℤ) + (p : ℤ) ^ A * (z.val : ℤ)) -
              (f.eval (y.val : ℤ) + (p : ℤ) ^ (l - 1) * g.eval (y.val : ℤ) * (z.val : ℤ)) := by
          have heval_comp : f.eval ((y.val : ℤ) + (p : ℤ) ^ A * (z.val : ℤ)) =
              (f.comp (C (y.val : ℤ) + C ((p : ℤ) ^ A) * X)).eval (z.val : ℤ) := by
            simp [Polynomial.eval_comp]
          rw [heval_comp]
          let Q := f.comp (C (y.val : ℤ) + C ((p : ℤ) ^ A) * X)
          have hQ0 : Q.coeff 0 = f.eval (y.val : ℤ) := by
            dsimp [Q]; rw [coeff_comp_C_add_C_mul_X, pow_zero, one_mul, taylor_coeff_zero]
          have hQ1 : Q.coeff 1 = (p : ℤ) ^ (l - 1) * g.eval (y.val : ℤ) := by
            dsimp [Q]
            rw [coeff_comp_C_add_C_mul_X, pow_one, taylor_coeff_one, hderiv_eq,
              Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, ← pow_add,
              show A + t = l - 1 by omega]
          have hQ_sum : Q.eval (z.val : ℤ) =
              ∑ r ∈ Finset.range (Q.natDegree + 2), Q.coeff r * (z.val : ℤ) ^ r :=
            Polynomial.eval_eq_sum_range' (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)) (z.val : ℤ)
          rw [hQ_sum, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, mul_one, pow_one,
            hQ0, hQ1]
          have hcancel : (∑ k ∈ Finset.range Q.natDegree,
                Q.coeff (k + 1 + 1) * (z.val : ℤ) ^ (k + 1 + 1)) +
              (p : ℤ) ^ (l - 1) * g.eval (y.val : ℤ) * (z.val : ℤ) + f.eval (y.val : ℤ) -
              (f.eval (y.val : ℤ) + (p : ℤ) ^ (l - 1) * g.eval (y.val : ℤ) * (z.val : ℤ)) =
              ∑ k ∈ Finset.range Q.natDegree,
                Q.coeff (k + 1 + 1) * (z.val : ℤ) ^ (k + 1 + 1) := by ring
          rw [hcancel, Nat.cast_pow]
          refine Finset.dvd_sum fun m _ ↦ ?_
          dsimp [Q]
          rw [coeff_comp_C_add_C_mul_X, ← pow_mul]
          have h2A : l ≤ A * (m + 1 + 1) := by
            have hl2A : l ≤ 2 * A := by dsimp [A]; omega
            exact hl2A.trans (by rw [mul_comm 2 A]; exact Nat.mul_le_mul_left A (by omega))
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) h2A) _) _
        rw [stdExp_int_div_eq_of_dvd hpl1 hdvd_l]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hfrac : ((f.eval (y.val : ℤ) +
              (p : ℤ) ^ (l - 1) * g.eval (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) /
              ((p ^ l : ℕ) : ℝ) =
            ((f.eval (y.val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ) +
              ((g.eval (y.val : ℤ) * (z.val : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
          have hpowR : ((p ^ l : ℕ) : ℝ) = (p : ℝ) ^ (l - 1) * (p : ℝ) := by
            rw [Nat.cast_pow]
            conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_add, pow_one]
          rw [hpowR]
          push_cast
          have hp_pow_ne : (p : ℝ) ^ (l - 1) ≠ 0 := pow_ne_zero _ hp_ne
          field_simp [hp_ne, hp_pow_ne]
        rw [hfrac, CircleMethod.stdExp_add]
      simp_rw [htaylor]
      rw [← Finset.mul_sum, sum_stdExp_linear_prime_pow_eq_zero hp hB1 hy, mul_zero]
  rw [hvanish, add_zero]
  have hpow1 : p * p ^ (l - 1) = p ^ l := by
    conv_rhs => rw [show l = 1 + (l - 1) by omega, pow_add, pow_one]
  let e1 : Fin p × Fin (p ^ (l - 1)) ≃ Fin (p ^ l) :=
    (finMulEquiv hp1 (Nat.one_le_pow (l - 1) p hp1)).trans (finCongr hpow1)
  have hpred1 : ∀ u : Fin p, ∀ w : Fin (p ^ (l - 1)),
      P_pred ((e1 (u, w)).val : ℤ) ↔ P_pred (u.val : ℤ) := by
    intro u w
    have hdvd_p : (p : ℤ) ∣ ((e1 (u, w)).val : ℤ) - (u.val : ℤ) := by
      change (p : ℤ) ∣ ((u.val + p * w.val : ℕ) : ℤ) - (u.val : ℤ)
      rw [show ((u.val + p * w.val : ℕ) : ℤ) - (u.val : ℤ) = (p : ℤ) * (w.val : ℤ) by
        push_cast; ring]
      exact dvd_mul_right _ _
    exact dvd_iff_of_dvd_sub (eval_sub_dvd_of_dvd hdvd_p g)
  rw [Finset.sum_filter, ← Equiv.sum_comp e1, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [hpred1 u]
  by_cases hu : P_pred (u.val : ℤ)
  · simp only [hu, ↓reduceIte]
    have hu' : (p : ℤ) ∣ g.eval (u.val : ℤ) := hu
    rw [ite_eq_left_iff.mpr fun h ↦ (h hu').elim]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hval : ((e1 (u, w)).val : ℤ) = (u.val : ℤ) + (p : ℤ) * (w.val : ℤ) := by
      change ((u.val + p * w.val : ℕ) : ℤ) = _; push_cast; rfl
    rw [hval]
  · simp only [hu, ↓reduceIte, Finset.sum_const_zero]
    have hu' : ¬ ((p : ℤ) ∣ g.eval (u.val : ℤ)) := hu
    rw [ite_eq_right_iff.mpr fun h ↦ (hu' h).elim]

/-- Properties of the shifted polynomial `f_u = pPrimPart p (f(u + p X) - f(u))` at a root `u` of
`g` modulo `p`. -/
lemma shift_poly_spec {k p : ℕ} (hp : p.Prime) {f : ℤ[X]} (hf : IsPrimPolyUpTo k p f)
    (u : ℤ) (hu : (p : ℤ) ∣ (pPrimPart p f.derivative).eval u) :
    let h_u := f.comp (C u + C (p : ℤ) * X) - C (f.eval u)
    let σ_u := pValPoly p h_u
    let f_u := pPrimPart p h_u
    let gbar := (pPrimPart p f.derivative).map (Int.castRingHom (ZMod p))
    2 ≤ σ_u ∧ σ_u ≤ k ∧ IsPrimPolyUpTo k p f_u ∧
      h_u = C ((p : ℤ) ^ σ_u) * f_u ∧
      1 ≤ gbar.rootMultiplicity (u : ZMod p) ∧
      derivDegMod p f_u ≤ gbar.rootMultiplicity (u : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h_u σ_u f_u gbar
  have hd_ne := deriv_ne_zero_of_isPrimPolyUpTo hp hf
  set t := pValPoly p f.derivative
  set g := pPrimPart p f.derivative
  obtain ⟨hderiv_eq, hg_prim, _, _⟩ := pPrimPart_spec hp hd_ne
  have hex_j1 : ∃ j₁ ∈ Finset.Icc 1 k, ¬ ((p : ℤ) ∣ (f.taylor u).coeff j₁) := by
    by_contra! hall
    rcases hf.2.2 with ⟨j₀, hj₀_mem, hj₀_ndvd⟩
    let fbar := f.map (Int.castRingHom (ZMod p))
    have hfbar_j0 : fbar.coeff j₀ ≠ 0 := by
      rw [Polynomial.coeff_map, Int.coe_castRingHom]
      exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hj₀_ndvd
    have htaylor_deg : (f.taylor u).natDegree ≤ k := by
      rw [taylor_apply, show X + C u = C u + C 1 * X by simp [add_comm]]
      exact (natDegree_comp_linear_le f u 1).trans hf.1
    have htbar_const : fbar.taylor (u : ZMod p) = C ((fbar.taylor (u : ZMod p)).coeff 0) := by
      ext r
      rcases r with _ | r
      · simp
      · rw [Polynomial.coeff_C_succ]
        have hmap_t : fbar.taylor (u : ZMod p) = (f.taylor u).map (Int.castRingHom (ZMod p)) := by
          dsimp [fbar]; rw [map_taylor]; rfl
        rw [hmap_t, Polynomial.coeff_map]
        rcases le_or_gt (r + 1) k with hrk | hgt
        · rw [Int.coe_castRingHom]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
            (hall (r + 1) (Finset.mem_Icc.mpr ⟨by omega, hrk⟩))
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt htaylor_deg hgt), map_zero]
    have hfbar_eq := Polynomial.sum_taylor_eq fbar (u : ZMod p)
    rw [htbar_const, Polynomial.sum_C_index (by simp)] at hfbar_eq
    simp only [pow_zero, mul_one] at hfbar_eq
    have hj0_pos : 1 ≤ j₀ := (Finset.mem_Icc.mp hj₀_mem).1
    rw [← hfbar_eq, Polynomial.coeff_C_of_ne_zero (by omega)] at hfbar_j0
    exact hfbar_j0 rfl
  rcases hex_j1 with ⟨j₁, hj₁_mem, hj₁_ndvd⟩
  obtain ⟨hj₁1, hj₁k⟩ := Finset.mem_Icc.mp hj₁_mem
  have hhu_c0 : h_u.coeff 0 = 0 := by
    dsimp only [h_u]
    rw [coeff_sub, coeff_comp_C_add_C_mul_X, pow_zero, one_mul, taylor_coeff_zero, coeff_C_zero,
      sub_self]
  have hhu_coeff_pos : ∀ r : ℕ, 1 ≤ r → h_u.coeff r = (p : ℤ) ^ r * (f.taylor u).coeff r := by
    intro r hr
    dsimp only [h_u]
    rw [coeff_sub, coeff_comp_C_add_C_mul_X, Polynomial.coeff_C_of_ne_zero (by omega), sub_zero]
  have hhu_ne : h_u ≠ 0 := by
    intro h0
    have hc := congr_arg (fun q : ℤ[X] ↦ q.coeff j₁) h0
    rw [coeff_zero, hhu_coeff_pos j₁ hj₁1] at hc
    have hp_ne : (p : ℤ) ^ j₁ ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
    have ht_ne : (f.taylor u).coeff j₁ ≠ 0 := fun hz ↦ hj₁_ndvd (by simp [hz])
    exact mul_ne_zero hp_ne ht_ne hc
  obtain ⟨hhu_eq, hfu_prim, hfu_deg, hσ_iff⟩ := pPrimPart_spec hp hhu_ne
  have hσ_ge2 : 2 ≤ σ_u := by
    refine (hσ_iff 2).mpr fun r ↦ ?_
    rcases r with _ | _ | r
    · simp [hhu_c0]
    · rw [hhu_coeff_pos 1 le_rfl, pow_one, taylor_coeff_one, hderiv_eq, Polynomial.eval_mul,
        Polynomial.eval_C]
      rcases hu with ⟨q, hq⟩
      rw [hq, show (p : ℤ) * ((p : ℤ) ^ t * ((p : ℤ) * q)) =
          (p : ℤ) ^ 2 * ((p : ℤ) ^ t * q) by ring]
      exact dvd_mul_right _ _
    · rw [hhu_coeff_pos (r + 2) (by omega)]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) _
  have hσ_lek : σ_u ≤ k := by
    have hnot : ¬ (j₁ + 1 ≤ σ_u) := by
      intro hle
      have hdvd := (hσ_iff (j₁ + 1)).mp hle j₁
      rw [hhu_coeff_pos j₁ hj₁1, pow_succ] at hdvd
      exact hj₁_ndvd ((mul_dvd_mul_iff_left
        (pow_ne_zero j₁ (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hdvd)
    omega
  have hhu_deg_le : h_u.natDegree ≤ k := by
    dsimp [h_u]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((natDegree_comp_linear_le f u (p : ℤ)).trans hf.1) (by simp))
  have hfu_c0 : f_u.coeff 0 = 0 := by
    have h := congr_arg (fun q : ℤ[X] ↦ q.coeff 0) hhu_eq
    rw [hhu_c0, coeff_C_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))
  have hfu_deg_le : f_u.natDegree ≤ k := hfu_deg.le.trans hhu_deg_le
  have hfu_prim_up : IsPrimPolyUpTo k p f_u := by
    refine ⟨hfu_deg_le, hfu_c0, ?_⟩
    obtain ⟨j, hj_ndvd⟩ := (isPrimitiveModPrime_iff_exists_not_dvd_coeff f_u p).mp
      hfu_prim
    have hj_ne0 : j ≠ 0 := fun h0 ↦ hj_ndvd (by simp [h0, hfu_c0])
    have hj_lek : j ≤ k := by
      by_contra hgt
      exact hj_ndvd (by simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt hfu_deg_le (not_le.mp hgt))])
    exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj_lek⟩, hj_ndvd⟩
  have hgbar_ne : gbar ≠ 0 := (isPrimitiveModPrime_def g p).mp hg_prim
  have hroot_g : gbar.IsRoot (u : ZMod p) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu
  have hm_pos : 1 ≤ gbar.rootMultiplicity (u : ZMod p) :=
    Nat.one_le_iff_ne_zero.mpr ((Polynomial.rootMultiplicity_pos hgbar_ne).mpr hroot_g).ne'
  obtain ⟨lg, gtilde, _, hlg_le, hgtilde_prim, hgtilde_deg, hg_comp⟩ :=
    exists_taylorShift_content_decomp (p := p) (r₀ := u) hg_prim hm_pos
  have hfud_ne := deriv_ne_zero_of_isPrimPolyUpTo hp hfu_prim_up
  obtain ⟨hfud_eq, hgu_prim, _, _⟩ := pPrimPart_spec hp hfud_ne
  have hchain : C ((p : ℤ) ^ (t + 1 + lg)) * gtilde =
      C ((p : ℤ) ^ (σ_u + pValPoly p f_u.derivative)) * pPrimPart p f_u.derivative := by
    have hd1 : h_u.derivative = C (p : ℤ) * f.derivative.comp (C u + C (p : ℤ) * X) := by
      dsimp [h_u]
      rw [derivative_sub, derivative_C, sub_zero, derivative_comp, derivative_add, derivative_C,
        zero_add, derivative_C_mul, derivative_X, mul_one, mul_comm]
    have hd2 : h_u.derivative =
        C ((p : ℤ) ^ (σ_u + pValPoly p f_u.derivative)) * pPrimPart p f_u.derivative := by
      conv_lhs => rw [hhu_eq, derivative_C_mul, hfud_eq]
      rw [← mul_assoc, ← C_mul, ← pow_add]
    rw [hderiv_eq, mul_comp, C_comp, hg_comp, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul] at hd1
    have hexp : (p : ℤ) * (p : ℤ) ^ t * (p : ℤ) ^ lg = (p : ℤ) ^ (t + 1 + lg) := by
      rw [pow_add, pow_add, pow_one]; ring
    rw [hexp] at hd1
    exact hd1.symm.trans hd2
  have hgu_eq : pPrimPart p f_u.derivative = gtilde :=
    eq_of_C_prime_pow_mul_eq hp hgu_prim hgtilde_prim hchain.symm
  have hdeg_drop : derivDegMod p f_u ≤ gbar.rootMultiplicity (u : ZMod p) := by
    dsimp [derivDegMod]
    rw [hgu_eq]
    exact hgtilde_deg.trans hlg_le
  exact ⟨hσ_ge2, hσ_lek, hfu_prim_up, hhu_eq, hm_pos, hdeg_drop⟩

/-- Periodicity collapse for `∑ w : Fin (p ^ (l - 1)), e(p ^ σ * f_u(w) / p ^ l)` when `σ < l`. -/
lemma sum_shift_eq_pow_mul_polyExpSum {p l σ : ℕ} (hp : p.Prime) (hσ2 : 2 ≤ σ)
    (hσl : σ < l) (f_u : ℤ[X]) :
    (∑ w : Fin (p ^ (l - 1)),
        CircleMethod.stdExp
          ((((p : ℤ) ^ σ * f_u.eval (w.val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ))) =
      ((p ^ (σ - 1) : ℕ) : ℂ) * polyExpSum (p ^ (l - σ)) f_u := by
  have hp1 : 1 ≤ p := hp.one_le
  let l' : ℕ := l - σ
  have hpow : p ^ l' * p ^ (σ - 1) = p ^ (l - 1) := by
    rw [← pow_add, show l' + (σ - 1) = l - 1 by omega]
  let e : Fin (p ^ l') × Fin (p ^ (σ - 1)) ≃ Fin (p ^ (l - 1)) :=
    (finMulEquiv (Nat.one_le_pow l' p hp1) (Nat.one_le_pow (σ - 1) p hp1)).trans (finCongr hpow)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  have hterm : ∀ w₁ : Fin (p ^ (σ - 1)), ∀ w₀ : Fin (p ^ l'),
      CircleMethod.stdExp
          ((((p : ℤ) ^ σ * f_u.eval ((e (w₀, w₁)).val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ)) =
        CircleMethod.stdExp (((f_u.eval (w₀.val : ℤ) : ℤ) : ℝ) / ((p ^ l' : ℕ) : ℝ)) := by
    intro w₁ w₀
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hfrac : ∀ m : ℤ,
        (((p : ℤ) ^ σ * m : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ) =
          (m : ℝ) / ((p ^ l' : ℕ) : ℝ) := fun m ↦ by
      have hpl : ((p ^ l : ℕ) : ℝ) = (p : ℝ) ^ σ * ((p ^ l' : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_pow, ← pow_add, show σ + l' = l by omega]
      rw [hpl]; push_cast
      have hpσ_ne : (p : ℝ) ^ σ ≠ 0 := pow_ne_zero σ hp_ne
      exact mul_div_mul_left _ _ hpσ_ne
    rw [hfrac]
    refine stdExp_int_div_eq_of_dvd (Nat.one_le_pow l' p hp1) ?_
    refine eval_sub_dvd_of_dvd ?_ f_u
    change ((p ^ l' : ℕ) : ℤ) ∣ ((w₀.val + p ^ l' * w₁.val : ℕ) : ℤ) - (w₀.val : ℤ)
    rw [show ((w₀.val + p ^ l' * w₁.val : ℕ) : ℤ) - (w₀.val : ℤ) =
        ((p ^ l' : ℕ) : ℤ) * (w₁.val : ℤ) by push_cast; ring]
    exact dvd_mul_right _ _
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, polyExpSum]


set_option maxHeartbeats 500000 in
/-- Full inductive Stečkin--Hua bound for `polyExpSum (p ^ l) f`. -/
lemma norm_polyExpSum_prime_pow_le_ind {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hbase : ∀ (f : ℤ[X]), IsPrimPolyUpTo k p f →
      ‖polyExpSum p f‖ ≤ max 1 (derivDegMod p f : ℝ) * max ((k : ℝ) + 1) ((k : ℝ) ^ 3) *
        (p : ℝ) ^ (1 - 1 / (k : ℝ))) :
    ∀ (l : ℕ), 1 ≤ l → ∀ (f : ℤ[X]), IsPrimPolyUpTo k p f →
      ‖polyExpSum (p ^ l) f‖ ≤
        max 1 (derivDegMod p f : ℝ) * max ((k : ℝ) + 1) ((k : ℝ) ^ 3) *
          ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
  classical
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl f hf
    set Bk : ℝ := max ((k : ℝ) + 1) ((k : ℝ) ^ 3)
    have hBk_pos : 0 < Bk := by dsimp [Bk]; positivity
    have hBk_ge1 : (1 : ℝ) ≤ Bk :=
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1).trans (le_max_left _ _)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hexp_nonneg : 0 ≤ 1 - 1 / (k : ℝ) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le)
    rcases eq_or_lt_of_le hl with rfl | hl2
    · simpa [Bk] using hbase _ hf
    set t := pValPoly p f.derivative
    rcases lt_or_ge l (2 * t + 2) with hmid | hbig
    · have ht1 : 1 ≤ t := by omega
      have hpt_le : p ^ t ≤ k := pow_pValPoly_deriv_le hp hf
      have hp_lek : p ≤ k := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos ht1
          _ ≤ k := hpt_le
      have hpl_le : p ^ l ≤ k ^ 3 := by
        calc p ^ l
            ≤ p ^ (2 * t + 1) := Nat.pow_le_pow_right hp.pos (by omega)
          _ = (p ^ t) ^ 2 * p := by rw [pow_add, pow_one, pow_mul']
          _ ≤ k ^ 2 * k := Nat.mul_le_mul (Nat.pow_le_pow_left hpt_le 2) hp_lek
          _ = k ^ 3 := by ring
      have htriv : ‖polyExpSum (p ^ l) f‖ ≤ (p ^ l : ℕ) := by
        rw [polyExpSum]
        exact (norm_sum_le _ _).trans (by simp [CircleMethod.norm_stdExp])
      have hpl_ge1 : (1 : ℝ) ≤ ((p ^ l : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow l p hp.one_le
      have hrpow_ge1 : (1 : ℝ) ≤ ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
        simpa using Real.rpow_le_rpow zero_le_one hpl_ge1 hexp_nonneg
      have hmax1 : (1 : ℝ) ≤ max 1 (derivDegMod p f : ℝ) := le_max_left _ _
      calc ‖polyExpSum (p ^ l) f‖
          ≤ ((p ^ l : ℕ) : ℝ) := htriv
        _ ≤ (k : ℝ) ^ 3 := by exact_mod_cast hpl_le
        _ ≤ Bk := le_max_right _ _
        _ ≤ max 1 (derivDegMod p f : ℝ) * Bk * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            have h1 : Bk ≤ max 1 (derivDegMod p f : ℝ) * Bk :=
              le_mul_of_one_le_left hBk_pos.le hmax1
            exact h1.trans (le_mul_of_one_le_right (by positivity) hrpow_ge1)
    · have : Fact p.Prime := ⟨hp⟩
      have hd_ne := deriv_ne_zero_of_isPrimPolyUpTo hp hf
      set g := pPrimPart p f.derivative
      let gbar := g.map (Int.castRingHom (ZMod p))
      rw [polyExpSum_eq_sum_roots_of_ge hp hd_ne hbig]
      let R : Finset (Fin p) := (Finset.univ : Finset (Fin p)).filter
        (fun u ↦ (p : ℤ) ∣ g.eval (u.val : ℤ))
      have hbranch : ∀ u ∈ R,
          ‖∑ w : Fin (p ^ (l - 1)),
              CircleMethod.stdExp (((f.eval ((u.val : ℤ) + (p : ℤ) * (w.val : ℤ)) : ℤ) : ℝ) /
                ((p ^ l : ℕ) : ℝ))‖ ≤
            (gbar.rootMultiplicity (u.val : ZMod p) : ℝ) * Bk *
              ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
        intro u hu
        have hu_dvd : (p : ℤ) ∣ g.eval (u.val : ℤ) := (Finset.mem_filter.mp hu).2
        obtain ⟨hσ2, hσk, hfu_prim, hhu_eq, hm_pos, hdeg_drop⟩ :=
          shift_poly_spec hp hf (u.val : ℤ) hu_dvd
        let h_u := f.comp (C (u.val : ℤ) + C (p : ℤ) * X) - C (f.eval (u.val : ℤ))
        set σ_u := pValPoly p h_u
        set f_u := pPrimPart p h_u
        set m_u := gbar.rootMultiplicity (u.val : ZMod p)
        have hrew_sum : (∑ w : Fin (p ^ (l - 1)),
              CircleMethod.stdExp (((f.eval ((u.val : ℤ) + (p : ℤ) * (w.val : ℤ)) : ℤ) : ℝ) /
                ((p ^ l : ℕ) : ℝ))) =
            CircleMethod.stdExp (((f.eval (u.val : ℤ) : ℤ) : ℝ) / ((p ^ l : ℕ) : ℝ)) *
              ∑ w : Fin (p ^ (l - 1)),
                CircleMethod.stdExp ((((p : ℤ) ^ σ_u * f_u.eval (w.val : ℤ) : ℤ) : ℝ) /
                  ((p ^ l : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hev : f.eval ((u.val : ℤ) + (p : ℤ) * (w.val : ℤ)) =
              f.eval (u.val : ℤ) + (p : ℤ) ^ σ_u * f_u.eval (w.val : ℤ) := by
            have hc := congr_arg (fun q : ℤ[X] ↦ q.eval (w.val : ℤ)) hhu_eq
            change (f.comp (C (u.val : ℤ) + C (p : ℤ) * X) - C (f.eval (u.val : ℤ))).eval
                (w.val : ℤ) =
              (C ((p : ℤ) ^ σ_u) * f_u).eval (w.val : ℤ) at hc
            simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hc
            linarith
          rw [hev, Int.cast_add, add_div, CircleMethod.stdExp_add]
        rw [hrew_sum, norm_mul, CircleMethod.norm_stdExp, one_mul]
        rcases le_or_gt l σ_u with hlσ | hσl
        · have htriv : ‖∑ w : Fin (p ^ (l - 1)),
                CircleMethod.stdExp ((((p : ℤ) ^ σ_u * f_u.eval (w.val : ℤ) : ℤ) : ℝ) /
                  ((p ^ l : ℕ) : ℝ))‖ ≤ ((p ^ (l - 1) : ℕ) : ℝ) :=
            (norm_sum_le _ _).trans (by simp [CircleMethod.norm_stdExp])
          have hpow_le : ((p ^ (l - 1) : ℕ) : ℝ) ≤ ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (l - 1),
              ← Real.rpow_natCast (p : ℝ) l, ← Real.rpow_mul (by positivity)]
            refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
            have hlk : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlσ.trans hσk
            have hdiv : (l : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hlk hk_pos.le
            rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
            linarith [show (l : ℝ) * (1 - 1 / (k : ℝ)) = (l : ℝ) - (l : ℝ) / (k : ℝ) by ring]
          have hm1 : (1 : ℝ) ≤ (m_u : ℝ) * Bk := by
            have hmR : (1 : ℝ) ≤ (m_u : ℝ) := by exact_mod_cast hm_pos
            nlinarith
          exact htriv.trans (hpow_le.trans (le_mul_of_one_le_left (by positivity) hm1))
        · rw [sum_shift_eq_pow_mul_polyExpSum hp hσ2 hσl f_u, norm_mul, Complex.norm_natCast]
          have hih := ih (l - σ_u) (by omega) (by omega) f_u hfu_prim
          have hmax_mu : max 1 (derivDegMod p f_u : ℝ) ≤ (m_u : ℝ) :=
            max_le (by exact_mod_cast hm_pos) (by exact_mod_cast hdeg_drop)
          have hpow_combine : ((p ^ (σ_u - 1) : ℕ) : ℝ) *
                ((p ^ (l - σ_u) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) ≤
              ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
              ← Real.rpow_natCast (p : ℝ) (σ_u - 1),
              ← Real.rpow_natCast (p : ℝ) (l - σ_u),
              ← Real.rpow_natCast (p : ℝ) l,
              ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity),
              ← Real.rpow_add (Nat.cast_pos.mpr hp.pos)]
            refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
            have hσkR : (σ_u : ℝ) ≤ (k : ℝ) := by exact_mod_cast hσk
            have hdiv : (σ_u : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hσkR hk_pos.le
            rw [Nat.cast_sub (by omega : 1 ≤ σ_u), Nat.cast_sub hσl.le, Nat.cast_one]
            linarith [show ((l : ℝ) - (σ_u : ℝ)) * (1 - 1 / (k : ℝ)) =
                (l : ℝ) * (1 - 1 / (k : ℝ)) - (σ_u : ℝ) + (σ_u : ℝ) / (k : ℝ) by ring]
          calc ((p ^ (σ_u - 1) : ℕ) : ℝ) * ‖polyExpSum (p ^ (l - σ_u)) f_u‖
              ≤ ((p ^ (σ_u - 1) : ℕ) : ℝ) *
                  (max 1 (derivDegMod p f_u : ℝ) * Bk *
                    ((p ^ (l - σ_u) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hih (by positivity)
            _ ≤ ((p ^ (σ_u - 1) : ℕ) : ℝ) *
                  ((m_u : ℝ) * Bk * ((p ^ (l - σ_u) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) := by
                gcongr
            _ = (m_u : ℝ) * Bk *
                  (((p ^ (σ_u - 1) : ℕ) : ℝ) *
                    ((p ^ (l - σ_u) : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) := by ring
            _ ≤ (m_u : ℝ) * Bk * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow_combine (mul_nonneg (Nat.cast_nonneg _) hBk_pos.le)
      have hsum_mult : ∑ u ∈ R, gbar.rootMultiplicity (u.val : ZMod p) ≤ derivDegMod p f := by
        have himg : ∑ u ∈ R, gbar.rootMultiplicity (u.val : ZMod p) =
            ∑ r ∈ R.image (fun u : Fin p ↦ (u.val : ZMod p)), gbar.rootMultiplicity r := by
          refine Finset.sum_bij (fun u _ ↦ (u.val : ZMod p))
            (fun u hu ↦ Finset.mem_image_of_mem _ hu) ?_ ?_ (fun _ _ ↦ rfl)
          · intro x _ y _ hxy
            have h1 : x.val % p = y.val % p := by
              simpa [ZMod.natCast_eq_natCast_iff'] using hxy
            exact Fin.ext (by rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h1)
          · intro r hr
            rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
            exact ⟨u, hu, rfl⟩
        rw [himg]
        exact sum_rootMultiplicity_le_natDegree gbar _
      have hsum_R : (∑ u ∈ R, (gbar.rootMultiplicity (u.val : ZMod p) : ℝ)) ≤
          max 1 (derivDegMod p f : ℝ) :=
        (by exact_mod_cast hsum_mult :
          (∑ u ∈ R, (gbar.rootMultiplicity (u.val : ZMod p) : ℝ)) ≤
            (derivDegMod p f : ℝ)).trans (le_max_right _ _)
      calc ‖∑ u ∈ R, ∑ w : Fin (p ^ (l - 1)),
              CircleMethod.stdExp (((f.eval ((u.val : ℤ) + (p : ℤ) * (w.val : ℤ)) : ℤ) : ℝ) /
                ((p ^ l : ℕ) : ℝ))‖
          ≤ ∑ u ∈ R, ‖∑ w : Fin (p ^ (l - 1)),
              CircleMethod.stdExp (((f.eval ((u.val : ℤ) + (p : ℤ) * (w.val : ℤ)) : ℤ) : ℝ) /
                ((p ^ l : ℕ) : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ R, (gbar.rootMultiplicity (u.val : ZMod p) : ℝ) * Bk *
              ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := Finset.sum_le_sum hbranch
        _ = (∑ u ∈ R, (gbar.rootMultiplicity (u.val : ZMod p) : ℝ)) *
              (Bk * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) := by
            simp_rw [mul_assoc]; rw [← Finset.sum_mul]
        _ ≤ max 1 (derivDegMod p f : ℝ) * (Bk * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hsum_R (by positivity)
        _ = max 1 (derivDegMod p f : ℝ) * Bk * ((p ^ l : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by ring

end Intersective.CN
