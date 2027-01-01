import Intersective.PrimeDivisors
import Intersective.PrimeSum

/-! # Appendix B. Summing the divisor expansions

The formula for λᵥ converts both weighted sums to sums over squarefree
d ≤ V. The argument applies for every numerator a, whether reduced or
not, since the denominators have yet to be factored here.
-/
noncomputable section
open Finset ArithmeticFunction
namespace Intersective.Shifted

theorem average_divisors (V : ℕ) (F : ℕ → ℂ) :
    average V F = ∑ d ∈ sq V, ∑ v ∈ d.divisors, (moebius (d/v):ℂ) * F v := by
  simp only [average,weight,divisorWeight,sum_filter,Complex.ofReal_sum,sum_mul]
  rw [sum_comm,sq,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd0,hdV⟩ := mem_Icc.mp hd
  have he : d.divisors = (Icc 1 V).filter (fun v => v ∣ d) := by
    ext v
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun ⟨h,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hd0,(Nat.le_of_dvd hd0 h).trans hdV⟩,h⟩,
      fun ⟨_,h⟩ => ⟨h,(show 0 < d from hd0).ne'⟩⟩
  rw [he,sum_filter]
  by_cases hs : Squarefree d <;> simp [b,hs,apply_ite,ite_mul]

/-- The identity for C(a,q) follows directly from the Möbius formula for λᵥ. -/
theorem C_divisors (V : ℕ) (a : ℤ) {q : ℕ} (hq : 0 < q) :
    C V a q = ∑ d ∈ sq V, principal a q d := by
  rw [C,average_divisors]
  exact sum_congr rfl fun d hd => (principal_expansion a hq (mem_sq.mp hd).2).symm

/-- The analogous identity for B_H, using g_d at the shifted primes. -/
theorem B_divisors (V N : ℕ) (H θ : ℝ) :
    B V N H θ = ∑ d ∈ sq V, part N H θ d := by
  rw [B,average_divisors]
  refine sum_congr rfl fun d hd => ?_
  have hs := (mem_sq.mp hd).2
  trans ∑ v ∈ d.divisors, (moebius (d/v):ℂ) * ∑ n ∈ range (N+1),
    term H θ n * ((v.totient:ℂ) * pairWeight v ((n-1:ℕ):ZMod v))
  · refine sum_congr rfl fun v hv => ?_
    have hf := hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors hv)
    rw [paired_eq N H θ hf]
    simp_rw [prod_U_pairWeight hf]
  · simp only [part,g_expansion hs,mul_sum]
    rw [sum_comm (s := d.divisors)]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Intersective.Shifted
