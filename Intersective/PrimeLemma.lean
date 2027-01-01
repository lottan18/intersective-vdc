import Intersective.PrimeComplete
import Intersective.PrimeResidues

/-! # The local factors for shifted primes, §10.1 -/
noncomputable section
open Finset
open scoped Classical
namespace Intersective.Shifted

theorem S1_three (A : ℕ) : S1 3 A = 1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [S1_eq_sum, Fintype.sum_eq_single (0 : ZMod 3)]
  · norm_num [w, phase_zero]
  · intro t ht
    have h : t = 1 ∨ t = -1 := by
      revert ht
      exact (by decide : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1) t
    simp [w,ht,h]

/-- The prescribed CRT numerators are used in each of the local factors. -/
def Cstar (q : ℕ) (A : ℕ → ℕ) : ℂ :=
  if Squarefree q then ∏ p ∈ q.primeFactors, S1 p (A p) else 0

theorem C_expansion {a : ℤ} {q : ℕ} (V : ℕ) (hs : Squarefree q) {A : ℕ → ℕ}
    (hφ : ∀ x : ZMod q, phase a q x =
      ∏ p ∈ q.primeFactors, phase (A p) p (ZMod.cast x)) :
    C V a q = ∑ d ∈ sq V with d ∣ q,
      (∏ p ∈ d.primeFactors, (S1 p (A p) - S0 p (A p))) *
        ∏ p ∈ q.primeFactors \ d.primeFactors, S0 p (A p) := by
  let F (P : Finset ℕ) := (∏ p ∈ P, (S1 p (A p) - S0 p (A p))) *
    ∏ p ∈ q.primeFactors \ P, S0 p (A p)
  rw [C, average_congr V (fun v hv => T_prod_progressions hv hs hφ),
    average, expand hs, sum_subset_divisors hs V F]

theorem C_eq_Cstar {a : ℤ} {q V : ℕ} (hq : 0 < q) (ha : a.natAbs.Coprime q)
    (hV : q ≤ V) {A : ℕ → ℕ} (hφ : Squarefree q → ∀ x : ZMod q, phase a q x =
      ∏ p ∈ q.primeFactors, phase (A p) p (ZMod.cast x)) :
    C V a q = Cstar q A := by
  by_cases hs : Squarefree q
  · rw [Cstar,ite_eq_left hs,C,average_congr V (fun v hv => T_prod_progressions hv hs (hφ hs)),
      average,expand_small hs hV]
  · rw [Cstar,ite_eq_right hs,C,average_zero V (fun v hv => T_eq_zero hq ha hs hv)]

/-- For q at most V, a single choice of the local characters gives the exact
product. For q larger than V, the estimate remains uniform in V. -/
theorem lemma_9_2 {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ V : ℕ, 0 < V →
      C V 0 1 = 1 ∧ ∀ (a : ℤ) (q : ℕ), 0 < q → a.natAbs.Coprime q →
        ‖C V a q‖ ≤ B * (q:ℝ)^(-1 + ε) ∧
        (¬Squarefree q → C V a q = 0) ∧
        (q ≤ V → (C V a q).im = 0 ∧ 0 ≤ (C V a q).re ∧
          ∃ A : ℕ → ℕ, (Squarefree q → (∀ p ∈ q.primeFactors, (A p).Coprime p) ∧
            ∀ x : ZMod q, phase a q x =
              ∏ p ∈ q.primeFactors, phase (A p) p (ZMod.cast x)) ∧
            C V a q = Cstar q A) := by
  obtain ⟨B,hB,h⟩ := complete he
  refine ⟨B,hB,fun V hV => ⟨(h V hV).1,fun a q hq ha => ?_⟩⟩
  obtain ⟨hb,hn⟩ := (h V hV).2 a q hq ha
  refine ⟨hb,fun hs => average_zero V (fun v hv => T_eq_zero hq ha hs hv),fun hv =>
    ⟨(hn hv).1,(hn hv).2,?_⟩⟩
  by_cases hs : Squarefree q
  · obtain ⟨A,hA,hφ⟩ := phase_prod hs ha
    exact ⟨A,fun _ => ⟨hA,hφ⟩,C_eq_Cstar hq ha hv (fun _ => hφ)⟩
  · exact ⟨fun _ => 0,fun h' => (hs h').elim,C_eq_Cstar hq ha hv (fun h' => (hs h').elim)⟩

end Intersective.Shifted
