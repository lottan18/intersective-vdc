import Intersective.PrimeDivisorsProduct
import Intersective.PrimeCRTVariance

/-! # Appendix B. The divisor expansion of C_d

Use the same modulus M for all v dividing d. Projection of the units
onto the units modulo lcm(v,q) is uniform, so each complete sum can be
taken inside a single average.
-/
noncomputable section
open Finset ArithmeticFunction
namespace Intersective.Shifted

variable {M v d q : ℕ} {a : ℤ}

/-- Evaluate the local product against the additive character using
the units modulo any common multiple of v and q. -/
theorem T_lift [NeZero M] (a : ℤ) (hv : v ∣ M) (hq : q ∣ M) :
    T a q v = unitMean M (fun y =>
      (∏ p ∈ v.primeFactors, (Umod p (ZMod.cast (y-1)):ℂ)) *
        phase a q (ZMod.cast (y-1))) := by
  have hM := Nat.lcm_dvd hv hq
  let _ : NeZero (v.lcm q) := ⟨(Nat.pos_of_dvd_of_pos hM (NeZero.pos M)).ne'⟩
  let F (x : ZMod (v.lcm q)) :=
    (∏ p ∈ v.primeFactors, (Umod p (ZMod.cast x):ℂ)) * phase a q (ZMod.cast x)
  change unitMean (v.lcm q) (fun y => F (y-1)) = _
  rw [← unitMean_map_shift hM F]
  refine congrArg (unitMean M) (funext fun y => ?_)
  unfold F
  rw [cast_cast (Nat.dvd_lcm_right v q) hM]
  refine congrArg (· * _) (prod_congr rfl fun p hp => ?_)
  rw [cast_cast ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_lcm_left v q)) hM]

/-- With squarefree v, this is exactly the average of
φ(v)wᵥ(y−1)e(a(y−1)/q) from Appendix B. -/
theorem T_pair_lift [NeZero M] (a : ℤ) (hs : Squarefree v) (hv : v ∣ M) (hq : q ∣ M) :
    T a q v = unitMean M (fun y =>
      (v.totient:ℂ) * pairWeight v (ZMod.cast (y-1)) * phase a q (ZMod.cast (y-1))) := by
  rw [T_lift a hv hq]
  refine congrArg (unitMean M) (funext fun y => ?_)
  have he := congrArg Complex.ofReal (totient_pairWeight hs (ZMod.cast (y-1)))
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_prod] at he
  rw [he]
  exact congrArg (· * _) (prod_congr rfl fun p hp => by
    rw [cast_cast (Nat.dvd_of_mem_primeFactors hp) hv])

/-- The second divisor expansion on page 49. No coprimality of a and q
is needed for the identity. -/
theorem principal_expansion (a : ℤ) (hq : 0 < q) (hd : Squarefree d) :
    principal a q d = ∑ v ∈ d.divisors, (moebius (d/v):ℂ) * T a q v := by
  let M := d.lcm q
  let _ : NeZero M := ⟨(Nat.lcm_pos (Nat.pos_of_ne_zero hd.ne_zero) hq).ne'⟩
  have hdM : d ∣ M := Nat.dvd_lcm_left _ _
  have hqM : q ∣ M := Nat.dvd_lcm_right _ _
  let U' (y : ZMod M) (p : ℕ) := (Umod p (ZMod.cast (y-1)):ℂ)
  let e (y : ZMod M) := phase a q (ZMod.cast (y-1))
  trans ∑ v ∈ d.divisors, (moebius (d/v):ℂ) * unitMean M
    (fun y => (∏ p ∈ v.primeFactors, U' y p) * e y)
  · have he : principal a q d = unitMean M (fun y =>
        (∏ p ∈ d.primeFactors, (U' y p - 1)) * e y) := by
      simp only [principal,coeff,U',e,M,Complex.ofReal_sub,Complex.ofReal_one]
    rw [he]
    simp only [unitMean_eq_sum,product_sub_one_divisors hd,sum_mul,← mul_div_assoc,
      mul_sum,mul_assoc,← sum_div]
    rw [sum_comm (s := univ)]
  · refine sum_congr rfl fun v hv => ?_
    rw [T_lift a ((Nat.dvd_of_mem_divisors hv).trans hdM) hqM]

end Intersective.Shifted
