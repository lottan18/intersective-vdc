import Intersective.GridTail
import Intersective.LocalGeneral

/-! Comparing the value at zero to the next grid average.
A frequency is stored by magnitude. A negative choice conjugates the
whole product of local transforms, preserving its real part. -/
open Finset Real Squares.LowerAnalytic
noncomputable section
namespace Intersective

def loss (y : ℝ) (R K Q : ℕ) :=
  exp (-1 - 2 * √(1 + (R:ℝ)*y) * log ((K:ℝ) * log (2 * (Q : ℝ)))) / 2

section Step
variable {P : Finset ℕ} [∀ i : ↥P, Fact i.val.Prime]
    {S : Finset ℕ} {a : ℕ → ℝ} {a₀ y : ℝ} {R : ℕ}
    (D : ∀ i : ↥P, DigitSign i.val R)
    (hd : ∀ n ∈ S, (∀ i : ↥P, (n : ZMod i.val) ≠ 0 → (D i).φ n = 1) ∨
      (∀ i : ↥P, -(n : ZMod i.val) ≠ 0 → (D i).φ (-n) = 1))
    (hP : ∀ x, 0 ≤ cosineSum S id a a₀ x)
    (h₀ : 0 < cosineSum S id a a₀ 0)
    (hy : ∀ i : ↥P, (i.val : ℝ) ≤ y) (hR : 0 < R)

include hd hP h₀ hy hR in
theorem general_sector (z : ℂ) (hz : √((R : ℝ)*y) * |z.im| < z.re) :
    0 < (exponentialPolynomial S a (missing P) a₀ z).re := by
  let w (i : ↥P) := (D i).wt z.re z.im
  have hsec (i : ↥P) : √((R : ℝ)*i.val) * |z.im| ≤ z.re :=
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hy i)
      (Nat.cast_nonneg _))) (abs_nonneg _)).trans hz.le
  apply lt_of_lt_of_le (mul_pos (prod_pos (s := univ) (f := fun i => w i 0)
    (fun i _ => (D i).wt_zero_pos hR _ _ (hsec i))) h₀)
  refine product_average_atom_re w (posFrac P) S id a (missing P) a₀ z
    (fun i => (D i).wt_sum _ _) ?_ (fun i => (D i).wt_nonneg hR _ _ (hsec i))
    hP (fun _ => 0) (by simp [posFrac])
  intro n hn
  simp only [id_eq, posFrac, wave_grid]
  rw [← prod_decay]
  rcases hd n hn with hpos | hneg
  · refine congrArg Complex.re (prod_congr rfl ?_)
    intro i _
    simpa only [ZMod.natCast_eq_zero_iff, Complex.re_add_im, w] using
      ((D i).wt_char z.re z.im n (hpos i)).symm
  · rw [← Complex.conj_re (∏ i : ↥P, ∑ x, (w i x : ℂ) *
        ZMod.stdAddChar ((n : ZMod i.val) * x)), map_prod]
    refine congrArg Complex.re (prod_congr rfl ?_)
    intro i _
    rw [← wt_transform_neg]
    simpa only [neg_eq_zero, ZMod.natCast_eq_zero_iff, Complex.re_add_im, w] using
      ((D i).wt_char z.re z.im (-(n : ZMod i.val)) (hneg i)).symm

include hd hP h₀ hy hR in
theorem general_comparison (hy0 : 0 ≤ y) (hK : 0 < P.card)
    (Q : ℕ) [NeZero Q] (hQ : Q = ∏ p ∈ P, p) (hs : 1 ≤ log (2 * (Q : ℝ))) :
    loss y R P.card Q * cosineSum S id a a₀ 0 ≤
      (∑ x : ZMod Q, cosineSum S id a a₀ (x.val / (Q : ℝ))) / Q := by
  let F := exponentialPolynomial S a (missing P) a₀
  let s := log (2 * (Q : ℝ))
  let s₀ := 1 / (P.card : ℝ)
  have hs₀ : 0 < s₀ := by unfold s₀; positivity
  have hle : s₀ ≤ s := le_trans (one_div_le_one_div_of_le zero_lt_one
    (show (1 : ℝ) ≤ P.card by exact_mod_cast hK)) (by simpa [s] using hs)
  have hearly := no_jump P S id a a₀ hP (by simp) hK
  have hlate := grid_tail P (fun p hm => (Fact.out : (⟨p,hm⟩ : ↥P).val.Prime))
    Q hQ S a a₀ s hP le_rfl
  have hc := sector_comparison (exponentialPolynomial_differentiable S a (missing P) a₀)
    (exponentialPolynomial_ofReal S a (missing P) a₀) (mul_nonneg (Nat.cast_nonneg R) hy0)
    (general_sector D hd hP h₀ hy hR) hs₀ hle
  let b := 2 * √(1 + (R:ℝ)*y)
  have h := (mul_le_mul_of_nonneg_right hearly
    (rpow_nonneg (by positivity : 0 ≤ s₀ / s) b)).trans (hc.trans hlate)
  have hs' : 0 < s := hs₀.trans_le hle
  have he : s₀ / s = ((P.card : ℝ) * s)⁻¹ := by unfold s₀; field_simp
  rw [he, rpow_def_of_pos (by positivity), log_inv] at h
  have he' : loss y R P.card Q = exp (-1) * exp (-log (P.card * s) * b) / 2 := by
    rw [← exp_add]
    unfold loss b s
    ring_nf
  rw [he']
  linarith

end Step
end Intersective
