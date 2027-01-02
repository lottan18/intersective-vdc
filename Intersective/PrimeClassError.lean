import Intersective.PrimeClassMoment
import Intersective.PrimeResidueCharacters

/-! # Appendix B. Grouping the primes by their residue classes

The modulus in the sum is dr. The reduction a/q of b/(dr) is used only
in the phase and the complete sum. In particular no coprimality of d
and q is needed.
-/
noncomputable section
open Real Finset
namespace Intersective.Shifted

variable {q d r : ℕ} {a : ℤ}

/-- Group the terms in the error in (9) by residue class modulo dr. -/
theorem group_classes (N : ℕ) (H η : ℝ) [NeZero d] [NeZero r] (hq : 0 < q)
    (hm : d.lcm q ∣ d*r) :
    part N H (a/(q:ℝ)+η) d - principal a q d * integral H η =
      ∑ u : ZMod (d*r), residueError N H η u * amp a q d (ZMod.cast u) := by
  let : NeZero (d.lcm q) := ⟨Nat.lcm_ne_zero (NeZero.ne d) hq.ne'⟩
  have hp : unitMean (d.lcm q) (amp a q d) = principal a q d := by
    simp only [principal,coeff,Complex.ofReal_sub,Complex.ofReal_one]
    rfl
  rw [weighted_residue_error N H η (fun u : ZMod (d*r) => amp a q d (ZMod.cast u)),
    unitMean_map hm (amp a q d), hp, mul_comm (integral H η), part_rat N H η a q d hq]
  refine congrArg (· - principal a q d * integral H η) ?_
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : 0 < n
  · rw [ZMod.cast_natCast hm, amp_natCast a q d hn, ← mul_assoc]
    rfl
  · simp [Nat.eq_zero_of_not_pos hn,term,Λ']

theorem class_moment_bound [NeZero d] [NeZero r]
    (hd : Squarefree d) (hq : 0 < q) (hm : d.lcm q ∣ d*r) :
    ∑ u : ZMod (d*r), ‖amp a q d (ZMod.cast u)‖^2 ≤
      (r:ℝ) * 6 ^ d.primeFactors.card := by
  let : ∀ i : ↥d.primeFactors, NeZero i.val :=
    fun i => ⟨(Nat.prime_of_mem_primeFactors i.property).ne_zero⟩
  rw [class_moment hd hq hm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans (b := ∏ _i : ↥d.primeFactors, (6:ℝ)) (prod_le_prod₀ ?_ ?_) ?_
  · intro i _
    apply sum_nonneg
    exact fun _ _ => sq_nonneg _
  · intro i _
    let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    exact gLocal_bound
  · simp

/-- Cauchy–Schwarz on all classes, including the nonunits. -/
theorem class_error_sq (N : ℕ) {H η ε : ℝ} [NeZero d] [NeZero r]
    (hH : 0 < H) (hd : Squarefree d) (hq : 0 < q) (hm : d.lcm q ∣ d*r)
    (hsmall : (6:ℝ)^d.primeFactors.card ≤ H^ε)
    (he : ∑ u : ZMod (d*r), ‖residueError N H η u‖^2 ≤ H^(1+ε) * (1+H*|η|)) :
    ‖part N H (a/(q:ℝ)+η) d - principal a q d * integral H η‖ ≤
      H^(1/2+ε) * √((r:ℝ) * (1+H*|η|)) := by
  rw [group_classes N H η hq hm]
  let f := fun u : ZMod (d*r) => residueError N H η u
  let g := fun u : ZMod (d*r) => amp a q d (ZMod.cast u)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (∑ u, ‖f u‖ * ‖g u‖)^2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
      simp only [norm_mul,f,g]
    _ ≤ (∑ u, ‖f u‖^2) * (∑ u, ‖g u‖^2) :=
      sum_mul_sq_le_sq_mul_sq univ (fun u => ‖f u‖) (fun u => ‖g u‖)
    _ ≤ (H^(1+ε) * (1+H*|η|)) * (r * H^ε) :=
      mul_le_mul he ((class_moment_bound (a := a) hd hq hm).trans
        (mul_le_mul_of_nonneg_left hsmall (by positivity))) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hH.le,
        show (1/2 + ε)*((2:ℕ):ℝ) = (1+ε) + ε by push_cast; ring, rpow_add hH (1+ε) ε]
      ring

end Intersective.Shifted
