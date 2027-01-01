import Intersective.QuasiCNMoment
import Mathlib.Algebra.Polynomial.Taylor

/-! # Affine changes of variable at a prime

If f has degree d with 2 ≤ d ≤ k < p, the leading coefficient after
the substitution X ↦ uX + v determines u up to at most d choices.
For each u the next coefficient determines v. Forgetting the constant
term preserves the norm of the complete sum. Consequently at least
p(p−1)/d coefficient tuples in the moment have that same norm.
-/
noncomputable section
open Finset Polynomial
namespace Intersective.CN

variable {k p : ℕ} [Fact p.Prime]

/-- Complete polynomial sum over the prime field. -/
def fieldSum (f : (ZMod p)[X]) : ℂ := ∑ x : ZMod p, ZMod.stdAddChar (f.eval x)

/-- Nonconstant coefficients after the change of variable. -/
def affine (k : ℕ) (f : (ZMod p)[X]) (b : (ZMod p)ˣ × ZMod p) (j : Fin k) : ZMod p :=
  (f.taylor b.2).coeff (j.val+1) * (b.1 : ZMod p)^(j.val+1)

theorem affine_norm {f : (ZMod p)[X]} (hd : f.natDegree ≤ k) (b : (ZMod p)ˣ × ZMod p) :
    ‖primeSum (affine k f b)‖ = ‖fieldSum f‖ := by
  have heq : primeSum (affine k f b) * ZMod.stdAddChar (f.eval b.2) = fieldSum f := by
    unfold primeSum fieldSum
    rw [sum_mul]
    let E := (Equiv.mulLeft₀ (b.1 : ZMod p) b.1.ne_zero).trans (Equiv.addRight b.2)
    refine Fintype.sum_equiv E _ _ fun x => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    change _ = f.eval ((b.1 : ZMod p)*x+b.2)
    have hlt : (f.taylor b.2).natDegree < k+1 := by rw [natDegree_taylor]; omega
    rw [← taylor_eval, eval_eq_sum_range' hlt, sum_range_succ', pow_zero,
      mul_one, taylor_coeff_zero, ← Fin.sum_univ_eq_sum_range]
    simp only [affine, mul_pow, mul_assoc]
  rw [← heq, norm_mul, AddChar.norm_apply, mul_one]

private theorem taylor_injective {f : (ZMod p)[X]} (hd : 2 ≤ f.natDegree)
    (hp : f.natDegree < p) :
    Function.Injective (fun x => (f.taylor x).coeff (f.natDegree - 1)) := by
  let g := hasseDeriv (f.natDegree - 1) f
  have hdeg : g.natDegree < 2 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le _ _) (by omega)
  have hn : (f.natDegree : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hp
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  have hc : g.coeff 1 ≠ 0 := by
    have he : (1 + (f.natDegree - 1)).choose (f.natDegree - 1) = f.natDegree := by
      rw [add_comm, Nat.choose_succ_self_right, Nat.sub_add_cancel (by omega)]
    rw [show g = _ from rfl, hasseDeriv_coeff, he, add_comm 1,
      Nat.sub_add_cancel (by omega), coeff_natDegree]
    exact mul_ne_zero hn (leadingCoeff_ne_zero.mpr hf)
  intro x y hxy
  simp only [taylor_coeff] at hxy
  change g.eval x = g.eval y at hxy
  simp only [eval_eq_sum_range' hdeg, sum_range_succ, sum_range_zero,
    zero_add, pow_zero, mul_one, pow_one] at hxy
  exact mul_left_cancel₀ hc (add_left_cancel hxy)

theorem card_affine_le {f : (ZMod p)[X]} (hd : 2 ≤ f.natDegree)
    (hk : f.natDegree ≤ k) (hp : k < p) (a : Fin k → ZMod p) :
    #{b : (ZMod p)ˣ × ZMod p | affine k f b = a} ≤ k := by
  let j : Fin k := ⟨f.natDegree - 1, by omega⟩
  let m : Fin k := ⟨f.natDegree - 2, by omega⟩
  have hj : j.val + 1 = f.natDegree := by dsimp [j]; omega
  have hm : m.val + 1 = f.natDegree - 1 := by dsimp [m]; omega
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  have hne := leadingCoeff_ne_zero.mpr hf
  have hd' : 0 < f.natDegree := by omega
  let g := X ^ f.natDegree - C (a j / f.leadingCoeff)
  refine le_trans (b := g.roots.toFinset.card) ?_
    (g.roots.toFinset_card_le.trans ((card_roots_X_pow_sub_C hd' _).trans hk))
  apply card_le_card_of_injOn fun b => (b.1 : ZMod p)
  · intro b hb
    have hh : affine k f b = a := (mem_filter.mp hb).2
    have he := congrFun hh j
    rw [affine, hj, coeff_taylor_natDegree] at he
    change (b.1 : ZMod p) ∈ g.roots.toFinset
    rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hd' _), IsRoot.def,
      eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, eq_div_iff hne, mul_comm]
    exact he
  · rintro ⟨u,x⟩ hx ⟨v,y⟩ hy huv
    have hx' : affine k f (u,x) = a := (mem_filter.mp hx).2
    have hy' : affine k f (v,y) = a := (mem_filter.mp hy).2
    have hu : u = v := Units.ext huv
    subst v
    have he := congrFun (hx'.trans hy'.symm) m
    simp only [affine, hm] at he
    have hxy := taylor_injective hd (hk.trans_lt hp)
      (mul_right_cancel₀ (pow_ne_zero _ u.ne_zero) he)
    rw [hxy]

/-- The total moment dominates the contribution of the affine changes
of variable, allowing for the possible coincidences of coefficients. -/
theorem fieldSum_moment {f : (ZMod p)[X]} (hd : 2 ≤ f.natDegree)
    (hk : f.natDegree ≤ k) (hp : k < p) :
    ((p:ℝ)-1) * p * ‖fieldSum f‖^(2*k) ≤ (k:ℝ) * ((k:ℝ)^k * (p:ℝ)^(2*k)) := by
  have hp1 : 1 ≤ p := by omega
  calc
    _ = ∑ b : (ZMod p)ˣ × ZMod p, ‖primeSum (affine k f b)‖^(2*k) := by
      simp only [affine_norm hk, sum_const, card_univ, Fintype.card_prod,
        Fintype.card_units, ZMod.card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
    _ ≤ ∑ a : Fin k → ZMod p, (k:ℝ) * ‖primeSum a‖^(2*k) := by
      rw [← sum_fiberwise univ (affine k f)]
      refine sum_le_sum fun a _ => ?_
      calc
        _ = ∑ _b ∈ univ.filter (fun b => affine k f b = a), ‖primeSum a‖^(2*k) := by
          refine sum_congr rfl fun b hb => ?_
          rw [(mem_filter.mp hb).2]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_affine_le hd hk hp a))
            (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (primeSum_moment_le hp) (Nat.cast_nonneg _)

end Intersective.CN
