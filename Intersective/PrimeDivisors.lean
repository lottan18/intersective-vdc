import Intersective.PrimeDivisorsPrincipal
import Intersective.PrimeAnalytic

/-! # Appendix B. The divisor bound on the minor arcs

Each local complete sum is at most 4/p in magnitude. The divisor
expansion then costs exactly the number of divisors of d in the
triangle inequality.
-/
noncomputable section
open Finset ArithmeticFunction Filter Real
namespace Intersective.Shifted

theorem T_divisor_bound {a : ℤ} {q v : ℕ} (hq : 0 < q)
    (ha : a.natAbs.Coprime q) (hv : Squarefree v) :
    ‖T a q v‖ ≤ 4 ^ q.primeFactors.card / (q:ℝ) := by
  by_cases hs : Squarefree q
  · obtain ⟨f,g,hfg,hT⟩ := exists_factors_progressions hq ha hs
    rw [hT v hv,norm_prod]
    refine le_trans (b := ∏ p ∈ q.primeFactors, (4:ℝ)/p) ?_ ?_
    · refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
      obtain ⟨hf,hg,_⟩ := hfg p hp
      split
      · exact hg
      · exact hf.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    · rw [prod_div_distrib,prod_const,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  · rw [T_eq_zero hq ha hs hv,norm_zero]
    positivity

/-- The bound 2^ω(d) 4^ω(q) / q of Appendix B. -/
theorem principal_divisor_bound {a : ℤ} {q d : ℕ} (hq : 0 < q)
    (ha : a.natAbs.Coprime q) (hd : Squarefree d) :
    ‖principal a q d‖ ≤ 2 ^ d.primeFactors.card * 4 ^ q.primeFactors.card / (q:ℝ) := by
  rw [principal_expansion a hq hd]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _v ∈ d.divisors, (4:ℝ) ^ q.primeFactors.card / (q:ℝ) := by
      refine sum_le_sum fun v hv => ?_
      rw [norm_mul,Complex.norm_intCast]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (by exact_mod_cast abs_moebius_le_one (n := d/v))).trans
        (T_divisor_bound hq ha (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hv)))
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,squarefree_divisor_count hd,Nat.cast_pow,Nat.cast_ofNat,
        ← mul_div_assoc]

/-- The subpower estimate uniformly for 1 ≤ d,q ≤ N. -/
theorem principal_divisor_estimate {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (a : ℤ) (q d : ℕ), 0 < q → a.natAbs.Coprime q →
      Squarefree d → (d:ℝ) ≤ N → (q:ℝ) ≤ N →
        ‖principal a q d‖ ≤ (height N)^ε / q := by
  filter_upwards [small_powers (show 0 < ε/2 by positivity),
    height_tendsto.eventually_gt_atTop 0] with N h hH a q d hq ha hd hdN hqN
  refine (principal_divisor_bound hq ha hd).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hd' := (h d (Nat.pos_of_ne_zero hd.ne_zero) hdN).1
  have hq' := (h q hq hqN).1
  have hl : (2:ℝ)^d.primeFactors.card ≤ height N^(ε/2) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 6) _).trans hd'
  have hr : (4:ℝ)^q.primeFactors.card ≤ height N^(ε/2) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (4:ℝ) ≤ 6) _).trans hq'
  exact (mul_le_mul hl hr (by positivity) (by positivity)).trans_eq
    (by rw [← rpow_add hH,add_halves])

end Intersective.Shifted
