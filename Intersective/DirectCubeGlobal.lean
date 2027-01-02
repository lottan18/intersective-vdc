import Intersective.DirectCubeDefs
import Intersective.SmallComplete
import Intersective.PrimeProduct

/-! # Section 3. Positivity of the product and truncation for cubes

The exponent 1/6 is fixed. For q ≤ V the average is the entire product.
At larger denominators Lemma 4.5 and the variation estimate of Section 5
bound the omitted terms.
-/
noncomputable section
open Finset Real Polynomial
namespace Intersective.DirectCube

private theorem positive_product {q : ℕ} {T : ℕ → ℂ}
    (hT : ∀ p ∈ q.primeFactors, (T p).im = 0 ∧ 0 ≤ (T p).re) :
    ∃ z : ℝ, 0 ≤ z ∧ (∏ p ∈ q.primeFactors, T p) / (q:ℂ) = (z:ℂ) := by
  refine ⟨(∏ p ∈ q.primeFactors, (T p).re) / q, div_nonneg
    (prod_nonneg (fun p hp => (hT p hp).2)) (by positivity), ?_⟩
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_prod]
  congr 1
  exact prod_congr rfl fun p hp => Complex.ext (by simp) (by simp [(hT p hp).1])

/-- When q ≤ V the Section 3 average, normalized by q, is nonnegative real. -/
theorem complete_small (fac : Factors) {V q : ℕ} [NeZero q] {a : ℤ}
    (hc : a.natAbs.Coprime q) (hv : q ≤ V) :
    ∃ z : ℝ, 0 ≤ z ∧ quasiC (X^3) intersective V (1/6) a q = (z:ℂ) := by
  obtain ⟨J,T,hT,ht⟩ := fac intersective hc
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  let R (i : q.primeFactors) := T i.val
  have hst (i : q.primeFactors) (j : ℕ) (hj : q.factorization i.val ≤ j) :
      R i j = (i.val:ℂ)^q.factorization i.val :=
    (hT _ i.property).2.1.stable _ ((hT _ i.property).1.trans hj)
  rw [quasiC, small_complete hq hv _ _ R (fun v h => by
    rw [ht v h, ← prod_coe_sort q.primeFactors]) hst]
  obtain ⟨z,hz,he⟩ := positive_product (q:=q) (T:=fun p => quasiStar p (J p) (T p) (1/6))
    (fun p hp => (hT p hp).2.2)
  refine ⟨z,hz,?_⟩
  rw [← he, ← prod_coe_sort q.primeFactors]
  congr 1
  exact prod_congr rfl fun i _ => star_stable (hT _ i.property).2.1.stable
    (hT _ i.property).1 _ _

/-- The local errors have product at most q times a subpower of q. -/
private theorem error_product (ε : ℝ) (he : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ q : ℕ, 0 < q →
      (∏ p ∈ q.primeFactors, (p:ℝ)^q.factorization p *
        (1 + 2 * quasiA 3 3 * (p:ℝ)^(-(1/3:ℝ)))) ≤ (q:ℝ) * (L * (q:ℝ)^ε) := by
  have hA := quasiA_nonneg (by norm_num : (2:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 3)
  obtain ⟨L,hL,h⟩ := Shifted.prime_cost (show 1 ≤ 1+2*quasiA 3 3 by linarith) he
  refine ⟨L,hL,fun q hq => ?_⟩
  rw [prod_mul_distrib]
  simp_rw [← Nat.cast_pow]
  rw [← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hq.ne']
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (h q hq)
  rw [← prod_const]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
    (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hp).one_le) (by norm_num)))

/-- Lemma 4.5 at exponent σ = 1/6. The reference point is the nonnegative
real product of the local stars, divided by q. -/
theorem complete (fac : Factors) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {V : ℝ}, 0 < V → ∀ {a : ℤ} {q : ℕ} [NeZero q],
      a.natAbs.Coprime q → ∃ z : ℝ, 0 ≤ z ∧
        ‖quasiC (X^3) intersective ⌊V⌋₊ (1/6) a q - (z:ℂ)‖ ≤
          V^(-(1/6:ℝ)) * (L * (q:ℝ)^ε) := by
  obtain ⟨L,hL,hprod⟩ := error_product ε he
  refine ⟨L,hL,fun {V} hV {a q} _ hc => ?_⟩
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  by_cases hv : q ≤ ⌊V⌋₊
  · obtain ⟨z,hz,heq⟩ := complete_small fac hc hv
    refine ⟨z,hz,?_⟩
    rw [heq, sub_self, norm_zero]
    have hL0 := zero_le_one.trans hL
    positivity
  obtain ⟨J,T,hT,ht⟩ := fac intersective hc
  let P (i : q.primeFactors) := i.val
  let R (i : q.primeFactors) := T (P i)
  let B (d : ℕ) := (d:ℝ)^(-(1/6:ℝ))
  let K := ⌊V⌋₊ + q
  have hp (i : q.primeFactors) : (P i).Prime := Nat.prime_of_mem_primeFactors i.property
  have hJ (i : q.primeFactors) : J (P i) ≤ K :=
    (hT _ i.property).1.trans ((Nat.factorization_lt _ hq.ne').le.trans (Nat.le_add_left _ _))
  have hmul (j : q.primeFactors → Fin (K+1)) :
      B (CompleteProduct.divisor P K j) = ∏ i, B (P i ^ (j i).val) := by
    unfold B CompleteProduct.divisor
    rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg _)]
  have h := CompleteProduct.prime_completeproduct P R B K hp Subtype.val_injective V hV
    (Nat.le_add_right _ _) (1/6) (by norm_num) (quasiWeight ⌊V⌋₊ (1/6))
    (fun v => quasiT (X^3) (quasiResidue (X^3) intersective v) v a q)
    (fun v hv _ => by rw [ht v (mem_Icc.mp hv).1, ← prod_coe_sort q.primeFactors])
    (fun _ hd => divisorWeight_sum _ _ hd) hmul (fun _ _ => by unfold B; positivity)
  have hE : (∏ i, CompleteProduct.localError P R B K (1/6) i) ≤ (q:ℝ) * (L * (q:ℝ)^ε) := by
    refine le_trans ?_ (hprod q hq)
    rw [← prod_coe_sort q.primeFactors]
    refine prod_le_prod₀ (fun i _ => ?_) (fun i _ =>
      QuasiLocal.localError P R i (hT _ i.property).2.1 (hJ i) (1/6))
    exact sum_nonneg fun j _ => by unfold B; positivity
  have hC : (∏ i, ∑ j : Fin (K+1), CompleteProduct.localTerm P R B K i j) =
      ∏ p ∈ q.primeFactors, quasiStar p (J p) (T p) (1/6) := by
    rw [← prod_coe_sort q.primeFactors]
    exact prod_congr rfl fun i _ =>
      QuasiLocal.localTerm_sum P R i (hT _ i.property).2.1 (hJ i) (1/6)
  rw [hC] at h
  obtain ⟨z,hz,heq⟩ := positive_product (q:=q) (T:=fun p => quasiStar p (J p) (T p) (1/6))
    (fun p hp => (hT p hp).2.2)
  refine ⟨z,hz,?_⟩
  rw [quasiC, ← heq, ← sub_div, norm_div, Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr hq)]
  exact h.trans ((mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ V^(-(1/6:ℝ)))).trans_eq
    (by ring))

end Intersective.DirectCube
