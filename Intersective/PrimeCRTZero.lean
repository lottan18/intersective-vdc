import Intersective.PrimeRadical

/-! # Appendix B. Cancellation for the principal coefficient

For d squarefree and q not squarefree, the same radical shifts as in
Lemma 10.2 preserve the local factors at all primes dividing d.
-/
noncomputable section
open Finset
namespace Intersective.Shifted
variable {a : ℤ} {q d : ℕ}

/-- Vanishing holds for arbitrary local factors of prime period. -/
theorem coeff_eq_zero (W : (s : ℕ) → ZMod s → ℝ)
    (hq : 0 < q) (ha : a.natAbs.Coprime q) (hsq : ¬Squarefree q) (hd : Squarefree d) :
    coeff W a q d = 0 := by
  let M := d.lcm q
  have hM : 0 < M := Nat.lcm_pos (Nat.pos_of_ne_zero hd.ne_zero) hq
  let : NeZero M := ⟨hM.ne'⟩
  let : NeZero q := ⟨hq.ne'⟩
  have hMd : d ∣ M := Nat.dvd_lcm_left _ _
  have hMq : q ∣ M := Nat.dvd_lcm_right _ _
  have hmul : M ∣ d*q := Nat.lcm_dvd_mul d q
  let t (j : ZMod q) := (rad (d*q) : ZMod M) * j.val
  have ht (j : ZMod q) (p : ℕ) (hp : p ∈ M.primeFactors) :
      (ZMod.cast (t j) : ZMod p) = 0 :=
    rad_shift_zero (mul_ne_zero hd.ne_zero hq.ne') hmul p hp _
  let F (x : ZMod M) :=
    (∏ p ∈ d.primeFactors, (W p (ZMod.cast (x - 1)) : ℂ)) *
      phase a q (ZMod.cast (x-1))
  have hF (x : ZMod M) (j : ZMod q) :
      F (x + t j) = F x * phase a q (rad (d*q) * j) := by
    unfold F
    rw [add_sub_right_comm, mul_assoc]
    congr 1
    · refine prod_congr rfl fun p hp => ?_
      have hpM := Nat.primeFactors_mono hMd hM.ne' hp
      rw [ZMod.cast_add (Nat.mem_primeFactors.mp hpM).2.1, ht j p hpM, add_zero]
    · rw [ZMod.cast_add hMq, show (ZMod.cast (t j) : ZMod q) = rad (d*q) * j by
        simp only [t,ZMod.cast_mul hMq,ZMod.cast_natCast hMq,ZMod.natCast_zmod_val],
        phase_eq,phase_eq,phase_eq,mul_add,AddChar.map_add_eq_mul]
  change unitMean M F = 0
  rw [unitMean_eq_sum, sum_units, sum_filter]
  refine (congrArg (· / (M.totient:ℂ)) ?_).trans (zero_div _)
  refine average_translates ha (not_dvd_rad_mul d hsq) _ (fun j => Equiv.addRight (t j)) ?_
  intro x j
  simp only [Equiv.coe_addRight,shift_unit_iff (ht j),hF,ite_mul,zero_mul]

theorem principal_eq_zero (hq : 0 < q) (ha : a.natAbs.Coprime q)
    (hsq : ¬Squarefree q) (hd : Squarefree d) : principal a q d = 0 :=
  coeff_eq_zero _ hq ha hsq hd

end Intersective.Shifted
