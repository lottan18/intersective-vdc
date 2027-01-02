import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Section 4. Truncating the product of local complete sums

Use a common finite cutoff J past all nonconstant local differences and
all valuations of the finitely many v under consideration.
-/
noncomputable section
open Finset
namespace Intersective
namespace CompleteProduct

/-- S(-1) is taken to be zero. -/
def diff (S : ℕ → ℂ) : ℕ → ℂ
  | 0 => S 0
  | j+1 => S (j+1) - S j

theorem telescope (S : ℕ → ℂ) {n J : ℕ} (hn : n ≤ J) :
    (∑ j : Fin (J+1), if j.val ≤ n then diff S j.val else 0) = S n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ n then diff S j else 0),
    ← sum_filter]
  have h : (range (J+1)).filter (fun j => j ≤ n) = range (n+1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [h, sum_range_succ']
  simp only [diff, sum_range_sub]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (p : ι → ℕ) (S : ι → ℕ → ℂ) (b : ℕ → ℝ) (J : ℕ)

def divisor (j : ι → Fin (J+1)) := ∏ i, p i ^ (j i).val

def localTerm (i : ι) (j : Fin (J+1)) : ℂ :=
  (b (p i ^ j.val) : ℂ) * diff (S i) j.val

def localError (ρ : ℝ) (i : ι) : ℝ :=
  ∑ j : Fin (J+1), (p i : ℝ) ^ ((j.val : ℝ) * ρ) * b (p i ^ j.val) * ‖diff (S i) j.val‖

/-- The CRT factorization, exact divisor weights and multiplicativity of b
give the truncated expansion, with coefficient zero above V. -/
theorem truncated (V : ℕ) (w : ℕ → ℝ) (T : ℕ → ℂ) (ν : ℕ → ι → ℕ)
    (hcrt : ∀ v ∈ Icc 1 V, w v ≠ 0 → T v = ∏ i, S i (ν v i))
    (hval : ∀ v ∈ Icc 1 V, ∀ i, ν v i ≤ J)
    (hdiv : ∀ v ∈ Icc 1 V, ∀ j, divisor p J j ∣ v ↔ ∀ i, (j i).val ≤ ν v i)
    (hw : ∀ j, divisor p J j ≤ V →
      (∑ v ∈ Icc 1 V with divisor p J j ∣ v, w v) = b (divisor p J j))
    (hb : ∀ j, b (divisor p J j) = ∏ i, b (p i ^ (j i).val)) :
    (∑ v ∈ Icc 1 V, (w v : ℂ) * T v) =
      ∑ j : ι → Fin (J+1), if divisor p J j ≤ V then
        ∏ i, localTerm p S b J i (j i) else 0 := by
  classical
  let Δ (j : ι → Fin (J+1)) := ∏ i, diff (S i) (j i).val
  have ht (v : ℕ) (hv : v ∈ Icc 1 V) : (w v : ℂ) * T v =
      ∑ j : ι → Fin (J+1), (if divisor p J j ∣ v then (w v : ℂ) else 0) * Δ j := by
    by_cases h : w v = 0
    · simp [h]
    have he (i : ι) := (telescope (S i) (hval v hv i)).symm
    rw [hcrt v hv h, prod_congr rfl (fun i _ => he i), Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [prod_ite_zero]
    simp only [mem_univ, forall_const, hdiv v hv j, Δ, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [sum_congr rfl ht, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul, ← sum_filter, ← Complex.ofReal_sum]
  by_cases hj : divisor p J j ≤ V
  · rw [hw _ hj, hb, ite_eq_left hj, Complex.ofReal_prod]
    simp only [localTerm, prod_mul_distrib, Δ]
  · have hempty : (Icc 1 V).filter (fun v => divisor p J j ∣ v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hvv, hd⟩ := mem_filter.mp hv
      exact hj ((Nat.le_of_dvd (mem_Icc.mp hvv).1 hd).trans (mem_Icc.mp hvv).2)
    simp [hempty, hj]

/-- The complete product lemma at a real cutoff V. Every omitted divisor
d satisfies V < d, so the tail costs at most V^(−ρ) times the product
of the local errors. -/
theorem completeproduct (V : ℝ) (hV : 0 < V) (ρ : ℝ) (hρ : 0 < ρ)
    (w : ℕ → ℝ) (T : ℕ → ℂ) (ν : ℕ → ι → ℕ)
    (hcrt : ∀ v ∈ Icc 1 ⌊V⌋₊, w v ≠ 0 → T v = ∏ i, S i (ν v i))
    (hval : ∀ v ∈ Icc 1 ⌊V⌋₊, ∀ i, ν v i ≤ J)
    (hdiv : ∀ v ∈ Icc 1 ⌊V⌋₊, ∀ j, divisor p J j ∣ v ↔ ∀ i, (j i).val ≤ ν v i)
    (hw : ∀ j, divisor p J j ≤ ⌊V⌋₊ →
      (∑ v ∈ Icc 1 ⌊V⌋₊ with divisor p J j ∣ v, w v) = b (divisor p J j))
    (hb : ∀ j, b (divisor p J j) = ∏ i, b (p i ^ (j i).val))
    (hb0 : ∀ i j, 0 ≤ b (p i ^ (j : ℕ))) :
    ‖(∑ v ∈ Icc 1 ⌊V⌋₊, (w v : ℂ) * T v) -
      (∏ i, ∑ j : Fin (J+1), localTerm p S b J i j)‖ ≤
      V ^ (-ρ) * ∏ i, localError p S b J ρ i := by
  rw [truncated p S b J ⌊V⌋₊ w T ν hcrt hval hdiv hw hb, norm_sub_rev,
    Fintype.prod_sum, ← sum_sub_distrib]
  unfold localError
  rw [Fintype.prod_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  have he : (∏ i, (p i : ℝ) ^ (((j i).val : ℝ) * ρ) * b (p i ^ (j i).val) *
      ‖diff (S i) (j i).val‖) =
      (divisor p J j : ℝ) ^ ρ * ‖∏ i, localTerm p S b J i (j i)‖ := by
    simp only [divisor, Nat.cast_prod, Nat.cast_pow, Real.rpow_natCast_mul (Nat.cast_nonneg _),
      prod_mul_distrib, localTerm, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hb0 _ _)]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity), mul_assoc]
  rw [he, ← mul_assoc]
  split
  · rw [sub_self, norm_zero]
    positivity
  · rename_i hj
    rw [sub_zero]
    apply le_mul_of_one_le_left (norm_nonneg _)
    rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    have hd : V < (divisor p J j : ℝ) := (Nat.floor_lt hV.le).mp (not_le.mp hj)
    exact Real.rpow_le_rpow hV.le hd.le hρ.le

/-- For distinct primes, the selection of local differences is precisely
the divisibility condition on the product of their prime powers. -/
theorem divisor_iff (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {v : ℕ} (hv : v ≠ 0) (j : ι → Fin (J+1)) :
    divisor p J j ∣ v ↔ ∀ i, (j i).val ≤ v.factorization (p i) := by
  constructor
  · intro h i
    exact ((hp i).pow_dvd_iff_le_factorization hv).mp
      ((dvd_prod_of_mem (fun l => p l ^ (j l).val) (mem_univ i)).trans h)
  · intro h
    suffices hprod : ∀ t : Finset ι, (∏ i ∈ t, p i ^ (j i).val) ∣ v from hprod univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [prod_insert hi]
      have hc : (p i ^ (j i).val).Coprime (∏ l ∈ t, p l ^ (j l).val) := by
        refine Nat.Coprime.prod_right fun l hl => Nat.Coprime.pow _ _ ?_
        exact (Nat.coprime_primes (hp i) (hp l)).mpr
          (fun he => hi (hinj he ▸ hl))
      exact hc.mul_dvd_of_dvd_of_dvd
        (((hp i).pow_dvd_iff_le_factorization hv).mpr (h i)) ih

/-- Specialization to the actual prime valuations. J can be chosen beyond
both V and the last nonzero local difference. -/
theorem prime_completeproduct (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (V : ℝ) (hV : 0 < V) (hJ : ⌊V⌋₊ ≤ J) (ρ : ℝ) (hρ : 0 < ρ)
    (w : ℕ → ℝ) (T : ℕ → ℂ)
    (hcrt : ∀ v ∈ Icc 1 ⌊V⌋₊, w v ≠ 0 → T v = ∏ i, S i (v.factorization (p i)))
    (hw : ∀ d ∈ Icc 1 ⌊V⌋₊, (∑ v ∈ Icc 1 ⌊V⌋₊ with d ∣ v, w v) = b d)
    (hb : ∀ j, b (divisor p J j) = ∏ i, b (p i ^ (j i).val))
    (hb0 : ∀ d, 0 < d → 0 ≤ b d) :
    ‖(∑ v ∈ Icc 1 ⌊V⌋₊, (w v : ℂ) * T v) -
      (∏ i, ∑ j : Fin (J+1), localTerm p S b J i j)‖ ≤
      V ^ (-ρ) * ∏ i, localError p S b J ρ i := by
  refine completeproduct p S b J V hV ρ hρ w T (fun v i => v.factorization (p i))
    hcrt ?_ ?_ ?_ hb (fun i j => hb0 _ (pow_pos (hp i).pos j))
  · intro v hv i
    obtain ⟨hv0,hvV⟩ := mem_Icc.mp hv
    exact (Nat.factorization_lt _ (Nat.ne_of_gt hv0)).le.trans (hvV.trans hJ)
  · intro v hv j
    exact divisor_iff p J hp hinj (Nat.ne_of_gt (mem_Icc.mp hv).1) j
  · intro j hj
    exact hw _ (mem_Icc.mpr ⟨prod_pos fun i _ => pow_pos (hp i).pos _, hj⟩)

end CompleteProduct
end Intersective
