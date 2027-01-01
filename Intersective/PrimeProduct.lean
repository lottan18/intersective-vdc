import Intersective.PrimeWeights

/-! # Section 10.1. The complete sum estimate at every denominator

The finite product argument uses only independence, local estimates,
and vanishing at prime squares. The bounds below are uniform in V.
-/
noncomputable section
open Filter Finset Real
namespace Intersective.Shifted

/-- A form of K^ω(n) ≪ n^ε with the implied constant uniform in n. -/
theorem prime_cost {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, 0 < n →
      K ^ n.primeFactors.card ≤ B * (n:ℝ)^ε := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually_ge_atTop K)
  refine ⟨K^M,one_le_pow₀ hK,fun n hn => ?_⟩
  let L (p : ℕ) := if p < M then K else 1
  have h0 : 0 ≤ K := zero_le_one.trans hK
  have h1 : (∏ p ∈ n.primeFactors, L p) ≤ K^M := by
    simp only [L, ← prod_filter, prod_const]
    apply pow_le_pow_right₀ hK
    exact (card_le_card (show (n.primeFactors.filter (· < M)) ⊆ range M from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans (card_range M).le
  have h2 : (∏ p ∈ n.primeFactors, (p:ℝ)^ε) ≤ (n:ℝ)^ε := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg _), ← Nat.cast_prod]
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)) hε.le
  rw [← prod_const]
  refine le_trans (b := ∏ p ∈ n.primeFactors, L p * (p:ℝ)^ε) ?_ ?_
  · refine prod_le_prod₀ (fun _ _ => h0) fun p hp => ?_
    unfold L
    split_ifs with h
    · have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      exact le_mul_of_one_le_right h0 (Real.one_le_rpow hp1 hε.le)
    · rw [one_mul]; exact hM p (le_of_not_gt h)
  · rw [prod_mul_distrib]
    exact mul_le_mul h1 h2 (prod_nonneg fun _ _ => by positivity) (by positivity)

def average (V : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ v ∈ Icc 1 V, (weight V v : ℂ) * A v

def C (V : ℕ) (a : ℤ) (q : ℕ) : ℂ := average V (T a q)

theorem average_congr (V : ℕ) {A B : ℕ → ℂ}
    (h : ∀ v : ℕ, Squarefree v → A v = B v) : average V A = average V B := by
  refine sum_congr rfl fun v _ => ?_
  by_cases hs : Squarefree v
  · rw [h v hs]
  · simp [weight_zero V hs]

theorem average_zero (V : ℕ) {A : ℕ → ℂ}
    (h : ∀ v : ℕ, Squarefree v → A v = 0) : average V A = 0 := by
  rw [average_congr (B := fun _ => 0) V h]
  simp [average]

/-- Exact CRT data for a squarefree q. -/
def Factors (A : ℕ → ℂ) (q : ℕ) : Prop :=
  ∃ f g : ℕ → ℂ, (∀ p ∈ q.primeFactors,
    ‖f p‖ ≤ 2 / (p:ℝ) ∧ ‖g p‖ ≤ 4 / (p:ℝ) ∧ (g p).im = 0 ∧ 0 ≤ (g p).re) ∧
    ∀ v : ℕ, Squarefree v → A v = ∏ p ∈ q.primeFactors, if p ∣ v then g p else f p

/-- At small denominators only the second factor survives at every prime. -/
theorem average_small {q V : ℕ} {A : ℕ → ℂ} (hs : Squarefree q)
    (hq : q ≤ V) (hf : Factors A q) :
    (average V A).im = 0 ∧ 0 ≤ (average V A).re ∧ (q = 1 → average V A = 1) := by
  obtain ⟨f,g,hfg,ha⟩ := hf
  rw [average_congr V ha, average, expand_small hs hq]
  have h : ∏ p ∈ q.primeFactors, g p =
      (↑(∏ p ∈ q.primeFactors, (g p).re) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact prod_congr rfl fun p hp => Complex.ext rfl (hfg p hp).2.2.1
  rw [h, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, prod_nonneg (fun p hp => (hfg p hp).2.2.2), ?_⟩
  rintro rfl
  simp

/-- Discarding the divisor cutoff only in the positive majorant. -/
theorem average_bound {q : ℕ} (V : ℕ) {A : ℕ → ℂ} (hs : Squarefree q)
    (hf : Factors A q) : ‖average V A‖ ≤ 8 ^ q.primeFactors.card / (q:ℝ) := by
  obtain ⟨f,g,hfg,ha⟩ := hf
  rw [average_congr V ha, average, expand hs]
  refine le_trans (b := ∏ p ∈ q.primeFactors, (‖g p - f p‖ + ‖f p‖)) ?_ ?_
  · rw [prod_add]
    refine (norm_sum_le _ _).trans (sum_le_sum fun P _ => ?_)
    split_ifs
    · simp only [norm_mul, norm_prod]; exact le_rfl
    · rw [norm_zero]; exact mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _)
        (prod_nonneg fun _ _ => norm_nonneg _)
  · refine le_trans (b := ∏ p ∈ q.primeFactors, (8:ℝ) / p) ?_ ?_
    · refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      obtain ⟨h₁,h₂,_⟩ := hfg p hp
      refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
      exact (add_le_add (add_le_add h₂ h₁) h₁).trans_eq (by ring)
    · rw [prod_div_distrib, prod_const, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]

/-- Combined output of the finite proof for a denominator with its exact
cutoff. The implied constant depends only on the exponent loss ε. -/
theorem bound_of_factors {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ (a : ℤ) (q : ℕ), 0 < q → a.natAbs.Coprime q →
      (Squarefree q → Factors (T a q) q) ∧
      (¬Squarefree q → ∀ v, Squarefree v → T a q v = 0)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ V : ℕ, 0 < V →
      C V 0 1 = 1 ∧ ∀ (a : ℤ) (q : ℕ), 0 < q → a.natAbs.Coprime q →
        ‖C V a q‖ ≤ B * (q:ℝ)^(-1 + ε) ∧
        (q ≤ V → (C V a q).im = 0 ∧ 0 ≤ (C V a q).re) := by
  obtain ⟨B,hB,h⟩ := prime_cost (by norm_num : (1:ℝ) ≤ 8) hε
  have hb : 0 < B := by linarith
  refine ⟨B,hB,fun V hV => ⟨?_,fun a q hq ha => ?_⟩⟩
  · exact (average_small squarefree_one hV
      ((hf 0 1 (by decide) (by simp)).1 squarefree_one)).2.2 rfl
  · obtain ⟨h₁,h₂⟩ := hf a q hq ha
    by_cases hs : Squarefree q
    · specialize h₁ hs
      refine ⟨(average_bound V hs h₁).trans ?_, fun hqV => ?_⟩
      · have hp : 0 < (q:ℝ) := by positivity
        rw [Real.rpow_add hp, Real.rpow_neg_one]
        refine (div_le_div_of_nonneg_right (h q hq) hp.le).trans_eq ?_
        ring
      · exact ⟨(average_small hs hqV h₁).1, (average_small hs hqV h₁).2.1⟩
    · rw [C, average_zero V (h₂ hs)]
      simp only [norm_zero, Complex.zero_im, Complex.zero_re]
      exact ⟨by positivity, fun _ => ⟨trivial,le_rfl⟩⟩

end Intersective.Shifted
