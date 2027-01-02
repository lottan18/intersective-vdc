import Intersective.QuasiRange

/-! Section 5. The global truncation estimate from the finite CRT product,
the prime-power estimates, and the sum over primes dividing q after (5.8). -/
open Real Finset
noncomputable section
namespace Intersective
namespace QuasiRange
variable {k : ℕ} {C c₀ L b : ℝ} (H : QuasiRange k C c₀ L b)
include H

theorem error_exponent {q : ℕ} {V : ℝ} (hq : 0 < q) (hqL : log q ≤ L) (hV : b * L ≤ log V) :
    2 * quasiA k C * (∑ p ∈ q.primeFactors, (1:ℝ) / (p:ℝ)^(1/(k:ℝ))) ≤
      log V * ((c₀ / L ^ (1/(k:ℝ))) / 2) := by
  have hk := H.hk
  have hL := H.hL
  have hA := quasiA_nonneg (by exact_mod_cast hk : 2 ≤ (k:ℝ)) H.hC
  have hl : 0 < L := by linarith
  have hlog := log_pos (by linarith : 1 < L)
  have hc := H.hc
  have h1 := (prime_sums hk hL le_rfl hc.le H.hu hq hqL).2
  let t := 1 / (k:ℝ)
  calc
    _ ≤ 2 * quasiA k C * ((8+18) * L^(1-t) / log L) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 * quasiA k C * (8+18)) * L^(1-t) / log L := by ring
    _ ≤ (b*c₀/2 * log L) * L^(1-t) / log L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right H.trim (by positivity)) hlog.le
    _ = b * L * ((c₀ / L^t) / 2) := by rw [rpow_sub hl, rpow_one]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hV (by positivity)

theorem error_product {q : ℕ} {V : ℝ} (hq : 0 < q) (hqL : log q ≤ L) (hV : b * L ≤ log V)
    (hV0 : 0 < V) :
    let σ := c₀ / L ^ (1/(k:ℝ))
    (∏ p ∈ q.primeFactors, (p:ℝ)^(q.factorization p) *
      (1 + 2 * quasiA k C * (p:ℝ)^(-(1/(k:ℝ))))) ≤ (q:ℝ) * V^(σ/2) := by
  intro σ
  have hA := quasiA_nonneg (by exact_mod_cast H.hk : 2 ≤ (k:ℝ)) H.hC
  rw [prod_mul_distrib]
  simp_rw [← Nat.cast_pow]
  rw [← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hq.ne']
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Real.rpow_def_of_pos hV0]
  refine le_trans ?_ (exp_le_exp.mpr (H.error_exponent hq hqL hV))
  rw [mul_sum, Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p _
  rw [rpow_neg (by positivity), one_div ((p:ℝ) ^ (1/(k:ℝ))), add_comm]
  exact add_one_le_exp _

theorem truncate {q : ℕ} {V : ℝ} (hq : 0 < q) (hqL : log q ≤ L) (hV : b * L ≤ log V)
    (hV0 : 0 < V) (J : ℕ → ℕ) (S : ℕ → ℕ → ℂ) (w : ℕ → ℝ) (T : ℕ → ℂ)
    (hl : ∀ p ∈ q.primeFactors, J p ≤ q.factorization p ∧
      QuasiLocal k C p (q.factorization p) (J p) (S p))
    (hcrt : ∀ v ∈ Icc 1 ⌊V⌋₊, w v ≠ 0 → T v = ∏ p ∈ q.primeFactors, S p (v.factorization p))
    (hw : ∀ d ∈ Icc 1 ⌊V⌋₊, (∑ v ∈ Icc 1 ⌊V⌋₊ with d ∣ v, w v) =
      (d:ℝ)^(-(c₀ / L ^ (1/(k:ℝ))))) :
    let σ := c₀ / L ^ (1/(k:ℝ))
    ‖(∑ v ∈ Icc 1 ⌊V⌋₊, (w v:ℂ) * T v) / q -
      (∏ p ∈ q.primeFactors, quasiStar p (J p) (S p) σ) / q‖ ≤ V^(-(σ/2)) := by
  intro σ
  let P (i : ↥q.primeFactors) := i.val
  let R (i : ↥q.primeFactors) := S (P i)
  let B (d : ℕ) := (d:ℝ)^(-σ)
  let K := ⌊V⌋₊ + q
  have hp (i : ↥q.primeFactors) : (P i).Prime := Nat.prime_of_mem_primeFactors i.property
  have hJ (i : ↥q.primeFactors) : J (P i) ≤ K :=
    (hl _ i.property).1.trans ((Nat.factorization_lt _ hq.ne').le.trans (Nat.le_add_left _ _))
  have hmul (j : ↥q.primeFactors → Fin (K+1)) :
      B (CompleteProduct.divisor P K j) = ∏ i, B (P i ^ (j i).val) := by
    unfold B CompleteProduct.divisor
    rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg _)]
  have h := CompleteProduct.prime_completeproduct P R B K hp Subtype.val_injective V hV0
    (Nat.le_add_right _ _) σ H.sigma.1 w T (by
      intro v hv hn
      rw [hcrt v hv hn]
      exact (prod_coe_sort _ (fun p => S p (v.factorization p))).symm)
    hw hmul (fun _ _ => by unfold B; positivity)
  have hE : (∏ i, CompleteProduct.localError P R B K σ i) ≤ (q:ℝ) * V^(σ/2) := by
    refine le_trans ?_ (H.error_product hq hqL hV hV0)
    rw [← prod_coe_sort q.primeFactors]
    refine prod_le_prod₀ (fun i _ => ?_) (fun i _ =>
      QuasiLocal.localError P R i (hl _ i.property).2 (hJ i) σ)
    exact sum_nonneg fun j _ => by unfold B; positivity
  have hC : (∏ i, ∑ j : Fin (K+1), CompleteProduct.localTerm P R B K i j) =
      ∏ p ∈ q.primeFactors, quasiStar p (J p) (S p) σ := by
    rw [← prod_coe_sort q.primeFactors]
    exact prod_congr rfl fun i _ => QuasiLocal.localTerm_sum P R i
      (hl _ i.property).2 (hJ i) σ
  rw [hC] at h
  rw [← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr hq)]
  refine h.trans ((mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ V^(-σ))).trans_eq ?_)
  rw [mul_left_comm, ← Real.rpow_add hV0, mul_comm (q:ℝ)]
  congr 2
  ring

end QuasiRange
end Intersective
