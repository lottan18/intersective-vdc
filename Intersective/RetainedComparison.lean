import Intersective.RetainedGrouping

/-! # Harnack comparison for the retained frequencies

The all-zero tuple gives the lower bound at time 1/|P|. The choice
of local weights for complex z enters only in the sector hypothesis.
-/
noncomputable section
open Finset Real Squares.LowerAnalytic
namespace Intersective.Retained

variable {P : Finset ℕ} [∀ i : ↥P, Fact i.val.Prime] {Q : ℕ} [NeZero Q]
    (hQ : Q = ∏ p ∈ P, p) {S : Finset ℕ} {d : ℕ} {a : ℕ → ℝ} {a₀ : ℝ}
    (hP : ∀ x, 0 ≤ retained S Q d a a₀ x)

include hQ hP in
omit [NeZero Q] in
theorem early (hK : 0 < P.card) :
    exp (-1) * retained S Q d a a₀ 0 ≤
      (exponentialPolynomial (support S Q d) a (M P d) a₀ ((1 / (P.card:ℝ) : ℝ) : ℂ)).re := by
  let s := 1 / (P.card:ℝ)
  have hs : 0 ≤ s := by unfold s; positivity
  let o : Positions P := fun _ => 0
  have he : location P d o = 0 := by simp [location,o,point]
  have hm : exp (-1) ≤ mass P s o := by
    have hh : 0 ≤ 1 - exp (-s) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    calc
      exp (-1) = ∏ _ : ↥P, exp (-s) := by
        rw [prod_const,card_univ,Fintype.card_coe,← exp_natCast_mul]
        congr 1
        unfold s
        field_simp
      _ ≤ _ := prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i _ => by
        simp only [o,walk,ite_true,le_add_iff_nonneg_right]
        positivity
  rw [← F_real hQ]
  have h := single_le_sum (f := fun x : Positions P =>
    mass P s x * retained S Q d a a₀ (location P d x))
      (fun x _ => mul_nonneg (mass_nonneg P hs x) (hP _)) (mem_univ o)
  rw [he] at h
  exact (mul_le_mul_of_nonneg_right hm (hP _)).trans h

include hQ hP in
theorem comparison {R : ℕ} {y : ℝ} (hy : 0 ≤ y) (hK : 0 < P.card)
    (hs : 1 ≤ log (2*(Q:ℝ)))
    (hsector : ∀ z : ℂ, √((R:ℝ)*y) * |z.im| < z.re →
      0 < (exponentialPolynomial (support S Q d) a (M P d) a₀ z).re) :
    loss y R P.card Q * retained S Q d a a₀ 0 ≤ retained S Q (d+1) a a₀ 0 := by
  let s := log (2 * (Q:ℝ))
  let s₀ := 1 / (P.card:ℝ)
  have hs₀ : 0 < s₀ := by unfold s₀; positivity
  have hle : s₀ ≤ s := (one_div_le_one_div_of_le zero_lt_one
    (by exact_mod_cast hK : (1:ℝ) ≤ P.card)).trans (by simpa using hs)
  have hs' : 0 < s := hs₀.trans_le hle
  have hearly := early hQ hP hK
  have hlate := late hQ hP (s := s) le_rfl
  have hc := sector_comparison
    (exponentialPolynomial_differentiable (support S Q d) a (M P d) a₀)
    (exponentialPolynomial_ofReal (support S Q d) a (M P d) a₀)
    (mul_nonneg (Nat.cast_nonneg R) hy) hsector hs₀ hle
  let c := 2 * √(1 + (R:ℝ)*y)
  have h := (mul_le_mul_of_nonneg_right hearly
    (rpow_nonneg (by positivity : 0 ≤ s₀ / s) c)).trans (hc.trans hlate)
  have he : s₀ / s = ((P.card:ℝ) * s)⁻¹ := by unfold s₀; field_simp
  rw [he,rpow_def_of_pos (by positivity),log_inv] at h
  have he' : loss y R P.card Q = exp (-1) * exp (-log (P.card * s) * c) / 2 := by
    rw [← exp_add]
    unfold loss c s
    ring_nf
  rw [he']
  linarith

end Intersective.Retained
