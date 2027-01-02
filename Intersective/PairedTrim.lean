import Intersective.PairedSector
import Intersective.PrimeProduct
import Intersective.QuasiUpperCut

/-! # Section 7. Truncating the product using (7.9)

We keep the real cutoff V throughout Lemma 4.5. Only the divisor sums
in v and the finite expansion of the product use integer indices.
-/
noncomputable section
open Polynomial Finset Real Filter
namespace Intersective.Paired

/-- The divisor bound with a fixed cost per prime. Use half the
exponent for the multiplicities and half for the number of primes. -/
theorem divisor_cost {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ q : ℕ, 0 < q →
      (∏ p ∈ q.primeFactors, D * ((q.factorization p:ℝ)+1) * (p:ℝ)^(q.factorization p))
        ≤ (q:ℝ) * (L * (q:ℝ)^ε) := by
  let c := min 1 ((2:ℝ)^(ε/2)-1)
  have hc : 0 < c := lt_min zero_lt_one
    (sub_pos.mpr (one_lt_rpow (by norm_num) (by positivity)))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hk : 1 ≤ D / c := (one_le_div hc).mpr (hc1.trans hD)
  obtain ⟨L,hL,h⟩ := Shifted.prime_cost hk (half_pos hε)
  refine ⟨L,zero_lt_one.trans_le hL,fun q hq => ?_⟩
  have hlocal (p : ℕ) (hp : p ∈ q.primeFactors) :
      D * ((q.factorization p:ℝ)+1) ≤ D/c * ((p:ℝ)^q.factorization p)^(ε/2) := by
    let m := q.factorization p
    have hcp : 1+c ≤ (p:ℝ)^(ε/2) := by
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hlim : c ≤ (2:ℝ)^(ε/2)-1 := min_le_right _ _
      exact le_trans (by linarith : 1+c ≤ (2:ℝ)^(ε/2))
        (rpow_le_rpow (by norm_num) hp2 (by positivity))
    have hx : ((m:ℝ)+1) * c ≤ ((p:ℝ)^m)^(ε/2) := by
      rw [← rpow_natCast_mul (by positivity), mul_comm (m:ℝ), rpow_mul_natCast (by positivity)]
      exact (le_trans (by linarith : ((m:ℝ)+1)*c ≤ 1+(m:ℝ)*c)
        (one_add_mul_le_pow (by linarith : -2 ≤ c) m)).trans
          (pow_le_pow_left₀ (by positivity) hcp m)
    exact le_trans (by field_simp; exact le_rfl :
      D * ((m:ℝ)+1) ≤ D/c * (((m:ℝ)+1) * c))
      (mul_le_mul_of_nonneg_left hx (zero_le_one.trans hk))
  have he : (∏ p ∈ q.primeFactors, (p:ℝ)^q.factorization p) = (q:ℝ) := by
    simp_rw [← Nat.cast_pow]
    rw [← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hq.ne']
  rw [prod_mul_distrib, he, mul_comm _ (q:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (prod_le_prod₀ (fun _ _ => mul_nonneg (zero_le_one.trans hD) (by positivity))
    hlocal).trans ?_
  rw [prod_mul_distrib, prod_const, Real.finsetProd_rpow _ _ (fun _ _ => by positivity), he]
  exact (mul_le_mul_of_nonneg_right (h q hq) (by positivity : 0 ≤ (q:ℝ)^(ε/2))).trans_eq
    (by rw [mul_assoc, ← rpow_add (by positivity), add_halves])

theorem complete_control {h : ℤ[X]} {F : Family} {B : Finset ℕ}
    {A σ : ℝ} {T : ℕ → ℤ → ℕ → ℂ}
    (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff)
    (hA : 0 ≤ A) (cn : ChenNechaev h.natDegree A) (g : Growth h.natDegree F)
    (loc : LocalEstimates h F B A) (fac : Factors h F T)
    (hs : 0 < σ) (hu : σ ≤ 1/(4*(h.natDegree:ℝ)))
    (hsmall : quasiA h.natDegree A * σ * badSum B h.natDegree σ ≤ 1/2) :
    CompleteControl h T σ := by
  intro ε hε
  obtain ⟨D,hD,hfirst⟩ := first_diff hk ha g hA cn loc hs.le hu
  obtain ⟨L,hL,hcost⟩ := divisor_cost (by linarith : 1 ≤ D+2) hε
  have ha' : 0 < (h.leadingCoeff:ℝ) := by exact_mod_cast ha
  refine ⟨L * (h.leadingCoeff:ℝ)^ε, by positivity, ?_⟩
  filter_upwards [(quasiX_tendsto h hk ha).eventually_ge_atTop 1] with N hX
  intro X V a q hq hc hqX
  have hX' : 1 ≤ X := hX
  have hX0 : 0 < X := by linarith
  have hV : 0 < V := by unfold V powerCutoff; positivity
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨Aq,hAq,hT⟩ := fac hc
  let P (i : q.primeFactors) := i.val
  let R (i : q.primeFactors) :=
    letI : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    S h F i.val (Aq i) (q.factorization i.val)
  let K := ⌊V⌋₊ + q
  have hp (i : q.primeFactors) : (P i).Prime := Nat.prime_of_mem_primeFactors i.property
  have hK : q ≤ K := Nat.le_add_left _ _
  refine ⟨_,complete_sector hk hA loc hs.le hu hsmall hK Aq hAq R (fun _ => rfl),?_⟩
  have herr := CompleteProduct.prime_completeproduct P R (b σ) K hp Subtype.val_injective V hV
    (Nat.le_add_right _ _) (σ/2) (half_pos hs) (weight ⌊V⌋₊ σ) (fun v => T v a q)
    (fun v hv _ => hT v (mem_Icc.mp hv).1) (fun _ hd => divisorWeight_sum _ _ hd)
    (b_divisor hp Subtype.val_injective σ K) (fun d _ => b_nonneg σ d)
  have hprod : (∏ i, CompleteProduct.localError P R (b σ) K (σ/2) i) ≤
      (q:ℝ) * (L * (q:ℝ)^ε) := by
    refine le_trans ?_ (hcost q hq)
    rw [← prod_coe_sort q.primeFactors]
    apply prod_le_prod₀
    · intro i _
      exact sum_nonneg fun j _ => mul_nonneg
        (mul_nonneg (by positivity) (b_nonneg _ _)) (norm_nonneg _)
    intro i _
    have hi := Nat.prime_of_mem_primeFactors i.property
    let : Fact i.val.Prime := ⟨hi⟩
    have hm := hi.factorization_pos_of_dvd hq.ne' (Nat.dvd_of_mem_primeFactors i.property)
    exact local_error P R i hi ((Nat.factorization_lt _ hq.ne').trans_le hK) hs.le hD
      (norm_S _ _ _ _ _) (stable loc hm (hAq i)) (hfirst i.val _ _ hm (hAq i))
  have hq' : (q:ℝ)^ε ≤ (h.leadingCoeff:ℝ)^ε * X^ε := by
    rw [← mul_rpow ha'.le hX0.le]
    exact rpow_le_rpow (by positivity) (hqX.trans
      (mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hX' (by norm_num)) ha'.le)) hε.le
  refine herr.trans ((mul_le_mul_of_nonneg_left
    (hprod.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq' hL.le)
      (Nat.cast_nonneg q))) (by positivity : 0 ≤ V^(-(σ/2)))).trans_eq ?_)
  rw [neg_div]
  ring

end Intersective.Paired
