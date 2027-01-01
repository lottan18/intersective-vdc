import Intersective.PrimeCRT
import Intersective.WeightedProgressionsShifted
import Intersective.PrimeProduct

/-! # The complete sum and the principal coefficients in the appendix -/

noncomputable section
open Finset
namespace Intersective.Shifted

def sq (V : ℕ) := (Icc 1 V).filter Squarefree

@[simp] theorem mem_sq {V d : ℕ} : d ∈ sq V ↔ (1 ≤ d ∧ d ≤ V) ∧ Squarefree d := by
  simp [sq]

theorem sum_subset_divisors {q : ℕ} (hs : Squarefree q) (V : ℕ)
    (F : Finset ℕ → ℂ) :
    (∑ d ∈ sq V with d ∣ q, F d.primeFactors) =
    ∑ P ∈ q.primeFactors.powerset, if (∏ p ∈ P, p) ≤ V then F P else 0 := by
  rw [← sum_filter]
  refine sum_bij' (fun d _ => d.primeFactors) (fun P _ => ∏ p ∈ P, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨h,hd⟩ := mem_filter.mp hd
    obtain ⟨⟨_,hV⟩,hf⟩ := mem_sq.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr (Nat.primeFactors_mono hd hs.ne_zero),
      by rwa [Nat.prod_primeFactors_of_squarefree hf]⟩
  · intro P hP
    obtain ⟨hp,hv⟩ := mem_filter.mp hP
    have hd := (prod_dvd_prod_of_subset P _ id (mem_powerset.mp hp)).trans
      (Nat.prod_primeFactors_dvd q)
    have hf := hs.squarefree_of_dvd hd
    exact mem_filter.mpr ⟨mem_sq.mpr ⟨⟨Nat.pos_of_ne_zero hf.ne_zero,hv⟩,hf⟩,hd⟩
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (mem_sq.mp (mem_filter.mp hd).1).2
  · intro P hP
    exact Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors
      (mem_powerset.mp (mem_filter.mp hP).1 hp)
  · intros; rfl

/-- The two conclusions of the complete-sum lemma, including q = 1. -/
theorem complete {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ V : ℕ, 0 < V →
      C V 0 1 = 1 ∧ ∀ (a : ℤ) (q : ℕ), 0 < q → a.natAbs.Coprime q →
        ‖C V a q‖ ≤ B * (q:ℝ)^(-1 + ε) ∧
        (q ≤ V → (C V a q).im = 0 ∧ 0 ≤ (C V a q).re) :=
  bound_of_factors hε fun _ _ hq ha =>
    ⟨exists_factors_progressions hq ha, fun hs _ hv => T_eq_zero hq ha hs hv⟩

theorem sum_principal (V : ℕ) {a : ℤ} {q : ℕ} (hq : 0 < q) (ha : a.natAbs.Coprime q) :
    (∑ d ∈ sq V, principal a q d) = C V a q := by
  by_cases hs : Squarefree q
  · obtain ⟨f,g,-,ht,hp⟩ := exists_factors_principal_progressions hq ha hs
    rw [C, average_congr V ht, average, expand hs, ← sum_subset_divisors hs, sum_filter]
    refine sum_congr rfl fun d hd => ?_
    have hd' := (mem_sq.mp hd).2
    rw [hp d hd']
    split_ifs with h
    · rw [prod_ite]
      have he : q.primeFactors.filter (fun p => p ∣ d) = d.primeFactors := by
        ext p
        rw [mem_filter]
        exact ⟨fun ⟨h₁,h₂⟩ => Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors h₁,h₂,hd'.ne_zero⟩,
          fun h₁ => ⟨Nat.primeFactors_mono h hq.ne' h₁,(Nat.mem_primeFactors.mp h₁).2.1⟩⟩
      have he' : q.primeFactors.filter (fun p => ¬p ∣ d) = q.primeFactors \ d.primeFactors := by
        rw [← he]
        ext p
        simp only [mem_filter,mem_sdiff]
        tauto
      rw [he,he']
    · rfl
  · rw [C, average_zero V (fun _ hv => T_eq_zero hq ha hs hv)]
    exact sum_eq_zero fun d hd => principal_eq_zero hq ha hs (mem_sq.mp hd).2

theorem principal_bound {a : ℤ} {q d : ℕ} (hq : 0 < q)
    (ha : a.natAbs.Coprime q) (hd : Squarefree d) :
    ‖principal a q d‖ ≤ 6 ^ q.primeFactors.card / (q:ℝ) := by
  by_cases hs : Squarefree q
  · obtain ⟨f,g,hfg,-,hp⟩ := exists_factors_principal_progressions hq ha hs
    rw [hp d hd]
    split_ifs
    · rw [norm_prod]
      refine le_trans (b := ∏ p ∈ q.primeFactors, (6:ℝ) / p) ?_ ?_
      · refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
        obtain ⟨h₁,h₂,_⟩ := hfg p hp
        split_ifs
        · exact (norm_sub_le _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))
        · exact h₁.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      · rw [prod_div_distrib, prod_const, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
    · rw [norm_zero]; positivity
  · rw [principal_eq_zero hq ha hs hd,norm_zero]; positivity

/-- The product in the d-th summand of the smoothed prime sum. -/
def g (d m : ℕ) : ℂ := ∏ s ∈ d.primeFactors, ((U s m : ℂ) - 1)

theorem prod_expand {v V : ℕ} (hv : Squarefree v) (hvV : v ≤ V) (m : ℕ) :
    (∏ s ∈ v.primeFactors, (U s m : ℂ)) = ∑ d ∈ sq V with d ∣ v, g d m := by
  unfold g
  rw [sum_subset_divisors hv V (fun P => ∏ s ∈ P, ((U s m : ℂ) - 1))]
  trans ∑ P ∈ v.primeFactors.powerset, ∏ s ∈ P, ((U s m : ℂ) - 1)
  · rw [← prod_add_one]; simp
  refine sum_congr rfl fun P hP => ?_
  have hd := (prod_dvd_prod_of_subset P _ id (mem_powerset.mp hP)).trans
    (Nat.prod_primeFactors_dvd v)
  exact (ite_eq_left ((Nat.le_of_dvd (Nat.pos_of_ne_zero hv.ne_zero) hd).trans hvV)).symm

theorem weighted_product (V m : ℕ) :
    average V (fun v => ∏ s ∈ v.primeFactors, (U s m : ℂ)) =
      ∑ d ∈ sq V, g d m := by
  trans ∑ v ∈ Icc 1 V, (weight V v : ℂ) * (∑ d ∈ sq V with d ∣ v, g d m)
  · refine sum_congr rfl fun v hv => ?_
    by_cases h : Squarefree v
    · dsimp only
      rw [prod_expand h (mem_Icc.mp hv).2]
    · simp [weight_zero V h]
  simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, ← sum_mul, ← Complex.ofReal_sum, weight_multiples (mem_sq.mp hd).2,
    ite_eq_left (mem_sq.mp hd).1.2, Complex.ofReal_one, one_mul]

end Intersective.Shifted
