import Intersective.PrimeResidueError

/-! # Appendix B. The second moment of g over all residue classes

At a prime s the sum on the units is (s−1) times the earlier variance.
The remaining class contributes one. The CRT gives the product over s|d,
and the lift from d to dr repeats each term r times.
-/
noncomputable section
open Finset Real
namespace Intersective.Shifted

/-- A residue modulo d occurs r times among the residues modulo dr. -/
theorem sum_cast_multiple {d r : ℕ} [NeZero d] [NeZero r] (f : ZMod d → ℝ) :
    ∑ x : ZMod (d*r), f (ZMod.cast x) = (r:ℝ) * ∑ y : ZMod d, f y := by
  let red := ZMod.castHom (dvd_mul_right d r) (ZMod d)
  have hu (y : ZMod d) :
      (∑ x : ZMod (d*r), f (red x + y)) = ∑ x : ZMod (d*r), f (red x) := by
    have he : red (y.val : ZMod (d*r)) = y := by rw [map_natCast, ZMod.natCast_zmod_val]
    simpa only [Equiv.coe_addRight, map_add, he] using
      Equiv.sum_comp (Equiv.addRight (y.val : ZMod (d*r))) (fun x => f (red x))
  have hl (x : ZMod (d*r)) : (∑ y : ZMod d, f (red x + y)) = ∑ y : ZMod d, f y :=
    Equiv.sum_comp (Equiv.addLeft (red x)) f
  have ht := sum_comm (s := (univ : Finset (ZMod d)))
    (t := (univ : Finset (ZMod (d*r)))) (f := fun y x => f (red x + y))
  simp only [hu,hl,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_mul,mul_assoc] at ht
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne d : (d:ℝ) ≠ 0) ht

def gLocal (s : ℕ) (t : ZMod s) : ℝ := (Umod s t - 1)^2

theorem gLocal_sum {s : ℕ} [hs : Fact s.Prime] :
    ∑ t : ZMod s, gLocal s t = (s.totient:ℝ) * variance s + 1 := by
  have h0 : (s.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hs.out.pos).ne'
  have hu : (∑ y : ZMod s with IsUnit y, gLocal s (y-1)) = (s.totient:ℝ) * variance s := by
    apply Complex.ofReal_injective
    have hv := U_variance (s := s)
    rw [unitMean_eq_sum,sum_units (fun y : ZMod s => ((Umod s (y-1) : ℂ) - 1)^2),
      div_eq_iff h0,mul_comm] at hv
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, gLocal,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one] using hv
  have hz : (∑ y : ZMod s with ¬ IsUnit y, gLocal s (y-1)) = 1 := by
    simp [sum_filter,isUnit_iff_ne_zero,gLocal,Umod,w_neg_one]
  rw [← Equiv.sum_comp (Equiv.subRight (1:ZMod s)) (gLocal s)]
  exact
    (sum_filter_add_sum_filter_not (univ : Finset (ZMod s)) IsUnit
      (fun y => gLocal s (y-1))).symm.trans (congrArg₂ (· + ·) hu hz)

theorem gLocal_bound {s : ℕ} [hs : Fact s.Prime] :
    ∑ t : ZMod s, gLocal s t ≤ 6 := by
  rw [gLocal_sum]
  have h : (s.totient:ℝ) ≤ s := by exact_mod_cast Nat.totient_le s
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs.out.pos
  have hh := mul_le_mul h (variance_le (s := s)) variance_nonneg hs'.le
  rw [mul_div_cancel₀ _ hs'.ne'] at hh
  linarith

/-- Equation on page 50 before the final application of Cauchy–Schwarz. -/
theorem class_moment {q d r : ℕ} {a : ℤ} [NeZero r]
    (hd : Squarefree d) (hq : 0 < q) (hm : d.lcm q ∣ d*r) :
    letI : NeZero d := ⟨hd.ne_zero⟩
    letI : ∀ i : ↥d.primeFactors, NeZero i.val :=
      fun i => ⟨(Nat.prime_of_mem_primeFactors i.property).ne_zero⟩
    ∑ u : ZMod (d*r), ‖amp a q d (ZMod.cast u)‖^2 =
      (r:ℝ) * ∏ i : ↥d.primeFactors, ∑ t : ZMod i.val, gLocal i.val t := by
  classical
  let : NeZero d := ⟨hd.ne_zero⟩
  let : ∀ i : ↥d.primeFactors, NeZero i.val :=
    fun i => ⟨(Nat.prime_of_mem_primeFactors i.property).ne_zero⟩
  let f (y : ZMod d) := ∏ s ∈ d.primeFactors, gLocal s (ZMod.cast (y-1))
  have he (u : ZMod (d*r)) : ‖amp a q d (ZMod.cast u)‖^2 = f (ZMod.cast u) := by
    rw [amp_norm hq, ← prod_pow]
    refine prod_congr rfl fun s hs => ?_
    have hsd := (Nat.mem_primeFactors.mp hs).2.1
    have hsm := hsd.trans (Nat.dvd_lcm_left d q)
    rw [sq_abs,gLocal,ZMod.cast_sub hsm,ZMod.cast_one hsm,cast_cast hsm hm,
      ZMod.cast_sub hsd,ZMod.cast_one hsd,cast_cast hsd (dvd_mul_right d r)]
  simp_rw [he]
  rw [sum_cast_multiple]
  apply congrArg ((r:ℝ) * ·)
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv ((Equiv.subRight (1:ZMod d)).trans (crt hd).toEquiv) _ _ fun u => ?_
  unfold f
  rw [← prod_coe_sort]
  refine prod_congr rfl fun i _ => ?_
  change gLocal i.val _ = gLocal i.val (crt hd (u-1) i)
  rw [crt_apply]

end Intersective.Shifted
