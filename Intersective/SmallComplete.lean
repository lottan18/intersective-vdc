import Intersective.QuasiCRT

/-! # Section 3. Exact factorization for q ≤ V

If a term is omitted by the cutoff, its index cannot divide q.
Some local difference in that product is therefore zero.
-/
noncomputable section
open Finset Real
namespace Intersective

theorem stable_diff {R : ℕ → ℂ} {J : ℕ} {z : ℂ}
    (hst : ∀ j, J ≤ j → R j = z) {j : ℕ} (hj : J < j) :
    CompleteProduct.diff R j = 0 := by
  cases j with
  | zero => omega
  | succ j => rw [CompleteProduct.diff, hst _ hj.le, hst j (by omega), sub_self]

theorem star_stable {R : ℕ → ℂ} {J K : ℕ} {z : ℂ}
    (hst : ∀ j, J ≤ j → R j = z) (hJ : J ≤ K) (p : ℕ) (σ : ℝ) :
    quasiStar p K R σ = quasiStar p J R σ := by
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hJ))
  intro j _ hj
  rw [mem_range] at hj
  rw [stable_diff hst (by omega : J < j), mul_zero]

theorem small_complete {q V : ℕ} (hq : 0 < q) (hv : q ≤ V) (σ : ℝ)
    (T : ℕ → ℂ) (R : q.primeFactors → ℕ → ℂ)
    (hcrt : ∀ v : ℕ, 0 < v → T v = ∏ i : q.primeFactors, R i (v.factorization i.val))
    (hst : ∀ (i : q.primeFactors) j, q.factorization i.val ≤ j →
      R i j = (i.val:ℂ)^q.factorization i.val) :
    (∑ v ∈ Icc 1 V, (quasiWeight V σ v : ℂ) * T v) =
      ∏ i : q.primeFactors, quasiStar i.val (q.factorization i.val) (R i) σ := by
  classical
  let P (i : q.primeFactors) := i.val
  let B (d : ℕ) := (d:ℝ)^(-σ)
  have hp (i : q.primeFactors) : (P i).Prime := Nat.prime_of_mem_primeFactors i.property
  have hmul (j : q.primeFactors → Fin (V+1)) :
      B (CompleteProduct.divisor P V j) = ∏ i, B (P i ^ (j i).val) := by
    unfold B CompleteProduct.divisor
    rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  have he (i : q.primeFactors) :
      (∑ j : Fin (V+1), CompleteProduct.localTerm P R B V i j) =
        quasiStar i.val (q.factorization i.val) (R i) σ := by
    rw [← star_stable (hst i) ((Nat.factorization_lt _ hq.ne').le.trans hv)]
    unfold CompleteProduct.localTerm B
    rw [Fin.sum_univ_eq_sum_range (fun j => ((((P i ^ j:ℕ):ℝ)^(-σ):ℝ):ℂ) *
      CompleteProduct.diff (R i) j)]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm (j:ℝ)]
  rw [CompleteProduct.truncated P R B V V (quasiWeight V σ) T
    (fun v i => v.factorization (P i))
    (fun v hv _ => hcrt v (mem_Icc.mp hv).1)
    (fun v hv i => (Nat.factorization_lt _ (Nat.ne_of_gt (mem_Icc.mp hv).1)).le.trans
      (mem_Icc.mp hv).2)
    (fun v hv j => CompleteProduct.divisor_iff P V hp Subtype.val_injective
      (Nat.ne_of_gt (mem_Icc.mp hv).1) j)
    (fun j hj => divisorWeight_sum _ _ (mem_Icc.mpr
      ⟨prod_pos fun i _ => pow_pos (hp i).pos _, hj⟩)) hmul, ← prod_congr rfl (fun i _ => he i),
    Fintype.prod_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  · rfl
  · rename_i hj
    have hnd : ¬ CompleteProduct.divisor P V j ∣ q :=
      fun hd => hj ((Nat.le_of_dvd hq hd).trans hv)
    rw [CompleteProduct.divisor_iff P V hp Subtype.val_injective hq.ne'] at hnd
    push Not at hnd
    obtain ⟨i,hi⟩ := hnd
    symm
    exact prod_eq_zero (mem_univ i) (by
      rw [CompleteProduct.localTerm, stable_diff (hst i) hi, mul_zero])

end Intersective
