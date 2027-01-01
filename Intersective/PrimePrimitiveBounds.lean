import Intersective.PrimeExplicitSpecs
import Mathlib.Tactic

/-! # Uniform elementary estimates for the Dirichlet explicit formula

The full sum through a real x differs from its half-jump version by
at most (log x)/2. For 2 ≤ x ≤ N and q ≤ N the logarithmic terms
and the error of the truncated explicit formula at height N are all
bounded by a constant times (log N)².
-/
noncomputable section
open Finset Real
open ArithmeticFunction hiding log
open scoped Classical
namespace Intersective.Shifted

def fullTwist {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, (vonMangoldt n:ℂ) * χ n

theorem norm_full_sub_half {q : ℕ} {x : ℝ} (hx : 1 ≤ x) (χ : DirichletCharacter ℂ q) :
    ‖fullTwist x χ - halfTwist x χ‖ ≤ log x / 2 := by
  have hs : fullTwist x χ = ∑ n ∈ Ioc 0 ⌊x⌋₊, (vonMangoldt n:ℂ) * χ n := by
    symm
    refine sum_subset Ioc_subset_Icc_self fun n hn hout => ?_
    have hzero : n = 0 := by
      rw [mem_Icc] at hn
      rw [mem_Ioc] at hout
      omega
    simp [hzero]
  rw [halfTwist, ← hs]
  split_ifs with h
  · rw [sub_sub_cancel, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg, show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
    have hv : vonMangoldt ⌊x⌋₊ ≤ log x :=
      vonMangoldt_le_log.trans_eq (congrArg log h.1)
    exact (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)).trans (by linarith)
  · rw [sub_self,norm_zero]
    exact div_nonneg (log_nonneg hx) (by norm_num)

theorem norm_full_two {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖fullTwist 2 χ‖ ≤ log 2 := by
  have hs : Icc 0 ⌊(2:ℝ)⌋₊ = {0,1,2} := by
    rw [show ⌊(2:ℝ)⌋₊ = 2 by norm_num]
    ext n
    simp only [mem_Icc, mem_insert, mem_singleton]
    omega
  have h := χ.norm_le_one (2 : ZMod q)
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  rw [fullTwist,hs]
  simp only [sum_insert (by decide : 0 ∉ ({1,2} : Finset ℕ)),
    sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), sum_singleton]
  simp only [ArithmeticFunction.map_zero, vonMangoldt_apply_prime Nat.prime_two, vonMangoldt_apply_one,
    Complex.ofReal_zero, zero_mul, zero_add, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Nat.cast_ofNat, abs_of_pos hp]
  exact mul_le_of_le_one_right hp.le h

private theorem log_errors {x N q : ℝ} (hx : 2 ≤ x) (hxn : x ≤ N) (hq : 1 ≤ q)
    (hqn : q ≤ N) (hl : 1 ≤ log N) :
    log x + x/N * (log (q*N*x))^2 ≤ 10 * (log N)^2 := by
  have hx0 : 0 < x := by linarith
  have hn0 : 0 < N := by linarith
  have hq0 : 0 < q := by linarith
  have hlx := log_le_log hx0 hxn
  have hlq := log_le_log hq0 hqn
  have hprod : 1 ≤ q*N*x :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hq (by linarith)) (by linarith)
  have hlog : log (q*N*x) ≤ 3 * log N := by
    rw [log_mul (by positivity) hx0.ne', log_mul hq0.ne' hn0.ne']
    linarith
  have hb := mul_le_of_le_one_left (sq_nonneg (log (q*N*x))) ((div_le_one hn0).mpr hxn)
  nlinarith [pow_le_pow_left₀ (log_nonneg hprod) hlog 2]

private theorem correction_terms {x N : ℝ} {z : ℂ} (hx : 2 ≤ x) (hxn : x ≤ N)
    (hz : ‖z‖ ≤ 1) :
    ‖(1/2:ℂ) * (log (x-1) : ℂ)‖ + ‖(1/2:ℂ) * z * (log (x+1) : ℂ)‖ ≤
      2 * log N := by
  have hn : 1 ≤ N := by linarith
  have ha : 1 ≤ x-1 := by linarith
  have hb : 1 ≤ x+1 := by linarith
  have hl1 := log_le_log (by linarith : 0 < x-1) (by linarith : x-1 ≤ N)
  have hl2 := log_le_log (by linarith : 0 < x+1) (by nlinarith : x+1 ≤ N^2)
  rw [log_pow] at hl2
  norm_num at hl2
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg ha),
    abs_of_nonneg (log_nonneg hb), show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  nlinarith [log_nonneg hn, mul_le_mul_of_nonneg_right hz (log_nonneg hb)]

theorem full_formula_error {q N : ℕ} {x C : ℝ} (χ : DirichletCharacter ℂ q)
    (hx : 2 ≤ x) (hxn : x ≤ N) (hq : 1 ≤ q) (hqn : q ≤ N)
    (hl : 1 ≤ log N) (hC : 0 < C) (Z c : ℂ)
    (hf : ‖halfTwist x χ - (-Z - (1/2:ℂ) * (log (x - 1) : ℂ) -
      (1/2:ℂ) * χ (-1) * (log (x + 1) : ℂ) + c)‖ ≤
        C * (log x + x/N * (log ((q:ℝ) * N * x)) ^ 2)) :
    ‖fullTwist x χ + Z - c‖ ≤ (3 + 10*C) * (log N)^2 := by
  let a := (1/2:ℂ) * (log (x-1) : ℂ)
  let b := (1/2:ℂ) * χ (-1) * (log (x+1) : ℂ)
  have hnorm := norm_full_sub_half (by linarith : 1 ≤ x) χ
  have hconst : ‖a‖ + ‖b‖ ≤ 2 * log N := correction_terms hx hxn (χ.norm_le_one _)
  have hbound := hf.trans (mul_le_mul_of_nonneg_left
    (log_errors hx hxn (by exact_mod_cast hq : 1 ≤ (q:ℝ)) (by exact_mod_cast hqn) hl) hC.le)
  rw [show fullTwist x χ + Z - c =
    ((fullTwist x χ - halfTwist x χ) + (halfTwist x χ - (-Z - a - b + c))) - (a + b) by abel]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hnorm hbound))
    ((norm_add_le _ _).trans hconst)).trans ?_)
  nlinarith [log_le_log (by linarith : 0 < x) hxn]

end Intersective.Shifted
