import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Field.ZMod

/-! # The diagonal moment count for prime-modulus polynomial sums

When p > k, equality of the first k power sums implies equality of all
the elementary symmetric functions. In particular each entry of the
second tuple occurs in the first. This gives k^k as an upper bound on
the number of possible second tuples, which suffices for our purpose.
-/
noncomputable section
open Finset MvPolynomial
namespace Intersective.CN

variable {k p : ℕ} [Fact p.Prime]

/-- The first k power sums of a k-tuple. -/
def powers (x : Fin k → ZMod p) (j : Fin k) := ∑ i, x i ^ (j.val + 1)

private lemma esymm_eq (hk : k < p) {x y : Fin k → ZMod p}
    (hxy : powers x = powers y) (m : ℕ) (hm : m ≤ k) :
    eval x (esymm (Fin k) (ZMod p) m) = eval y (esymm (Fin k) (ZMod p) m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm0 : m = 0
    · simp [hm0]
    have hne : (m : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) (hm.trans_lt hk)
    apply mul_left_cancel₀ hne
    have h := mul_esymm_eq_sum (Fin k) (ZMod p) m
    conv_lhs => rw [← map_natCast (eval x), ← map_mul, h]
    conv_rhs => rw [← map_natCast (eval y), ← map_mul, h]
    simp only [map_mul, map_sum, map_pow, map_neg, map_one]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨hs, hlt⟩ := mem_filter.mp ha
    have hass : a.1 + a.2 = m := mem_antidiagonal.mp hs
    have hpow : eval x (psum (Fin k) (ZMod p) a.2) = eval y (psum (Fin k) (ZMod p) a.2) := by
      have haux := congrFun hxy ⟨a.2 - 1, by omega⟩
      simp only [psum, map_sum, map_pow, eval_X]
      simpa only [powers, Nat.sub_add_cancel (show 1 ≤ a.2 by omega)] using haux
    rw [ih _ hlt (by omega), hpow]

private lemma vieta (x : Fin k → ZMod p) (z : ZMod p) :
    ∏ i, (z + x i) = ∑ j ∈ range (k + 1), eval x (esymm (Fin k) (ZMod p) j) * z ^ (k-j) := by
  have h := congrArg (Polynomial.eval₂RingHom (eval x) z)
    (prod_C_add_X_eq_sum_esymm (ZMod p) (Fin k))
  simpa only [map_prod, map_add, map_sum, map_mul, map_pow, Fintype.card_fin,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, eval_X] using h

private lemma mem_range_of_powers_eq (hk : k < p) {x y : Fin k → ZMod p}
    (hxy : powers x = powers y) (i : Fin k) : ∃ j, x j = y i := by
  have heq : ∏ j, (-y i + x j) = ∏ j, (-y i + y j) := by
    rw [vieta, vieta]
    refine sum_congr rfl fun m hm => ?_
    rw [esymm_eq hk hxy m (Nat.le_of_lt_succ (mem_range.mp hm))]
  have hz : ∏ j, (-y i + x j) = 0 :=
    heq.trans (prod_eq_zero (mem_univ i) (neg_add_cancel _))
  obtain ⟨j,_,hj⟩ := prod_eq_zero_iff.mp hz
  exact ⟨j,neg_add_eq_zero.mp hj |>.symm⟩

theorem card_powers_eq_le (hk : k < p) (x : Fin k → ZMod p) :
    #{y : Fin k → ZMod p | powers x = powers y} ≤ k ^ k := by
  have h : (univ.filter (fun y : Fin k → ZMod p => powers x = powers y)) ⊆
      univ.image (fun f : Fin k → Fin k => x ∘ f) := by
    intro y hy
    choose f hf using mem_range_of_powers_eq hk (mem_filter.mp hy).2
    exact mem_image.mpr ⟨f,mem_univ _,funext hf⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp))

end Intersective.CN
