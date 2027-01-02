import Intersective.PrimeComplete
import Intersective.PrimePairs

/-! # Appendix B. Expanding the squarefree product

A divisor v of a squarefree d selects a subset of the primes of d.
Möbius inversion on these divisors expands the product ∏(Uₛ−1).
-/
noncomputable section
open Finset ArithmeticFunction
namespace Intersective.Shifted

/-- The prime factors of v range over all subsets as v ranges over d's divisors. -/
theorem sum_prime_subsets {A : Type*} [AddCommMonoid A] {d : ℕ}
    (hd : Squarefree d) (F : Finset ℕ → A) :
    (∑ v ∈ d.divisors, F v.primeFactors) = ∑ P ∈ d.primeFactors.powerset, F P := by
  refine sum_bij' (fun v _ => v.primeFactors) (fun P _ => ∏ p ∈ P, p) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hv) hd.ne_zero)
  · intro P hP
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset P _ id
      (mem_powerset.mp hP)).trans (Nat.prod_primeFactors_dvd d),hd.ne_zero⟩
  · intro v hv
    exact Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hv))
  · intro P hP
    exact Nat.primeFactors_prod fun _ hp =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hP hp)
  · intros; rfl

theorem squarefree_divisor_count {d : ℕ} (hd : Squarefree d) :
    d.divisors.card = 2 ^ d.primeFactors.card := by
  simpa only [sum_const,smul_eq_mul,mul_one,card_powerset] using
    sum_prime_subsets hd (fun _ => (1:ℕ))

/-- Inclusion-exclusion for any collection of complex local factors. -/
theorem product_sub_one_divisors {d : ℕ} (hd : Squarefree d) (u : ℕ → ℂ) :
    (∏ p ∈ d.primeFactors, (u p - 1)) =
      ∑ v ∈ d.divisors, (moebius (d/v):ℂ) * ∏ p ∈ v.primeFactors, u p := by
  let f (v : ℕ) := ∏ p ∈ v.primeFactors, (u p - 1)
  let F (v : ℕ) := ∏ p ∈ v.primeFactors, u p
  have he (n : ℕ) (_ : 0 < n) (hn : Squarefree n) :
      ∑ v ∈ n.divisors, f v = F n := by
    unfold f F
    rw [sum_prime_subsets hn (fun P => ∏ p ∈ P, (u p - 1)),← prod_add_one]
    simp
  have hi := (sum_eq_iff_sum_mul_moebius_eq_on (f := f) (g := F)
    {n | Squarefree n} (fun _ _ h hn => Squarefree.squarefree_of_dvd h hn)).mp
    he d (Nat.pos_of_ne_zero hd.ne_zero) hd
  rw [Nat.sum_divisorsAntidiagonal' (f := fun j v => (moebius j:ℂ) * F v)] at hi
  exact hi.symm

/-- The product of Uₛ(m) is the combined weight φ(v)wᵥ(m). -/
theorem prod_U_pairWeight {v : ℕ} (hv : Squarefree v) (m : ℕ) :
    (∏ p ∈ v.primeFactors, (U p m:ℂ)) = (v.totient:ℂ) * pairWeight v (m:ZMod v) := by
  have he := congrArg Complex.ofReal (totient_pairWeight hv (m:ZMod v))
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_prod] at he
  rw [he]
  exact prod_congr rfl fun p hp => by rw [ZMod.cast_natCast (Nat.dvd_of_mem_primeFactors hp),U]

/-- The divisor expansion of g_d in Appendix B. -/
theorem g_expansion {d : ℕ} (hd : Squarefree d) (m : ℕ) :
    g d m = ∑ v ∈ d.divisors, (moebius (d/v):ℂ) * v.totient * pairWeight v (m:ZMod v) := by
  rw [g,product_sub_one_divisors hd (fun s => (U s m:ℂ))]
  refine sum_congr rfl fun v hv => ?_
  rw [prod_U_pairWeight (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors hv)),mul_assoc]

end Intersective.Shifted
