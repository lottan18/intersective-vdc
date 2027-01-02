import Intersective.Product
import Intersective.Fourier

/-! §1 and Appendix C. The infimum over witnesses and the maximum
over difference-free subsets of [1,N]. Frequencies are stored by magnitude. -/
open Finset
noncomputable section
namespace Intersective
open scoped Classical

def freqs (F : Set ℤ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun m => (m : ℤ) ∈ F ∨ -(m : ℤ) ∈ F

theorem mem_freqs {F : Set ℤ} {N m : ℕ} :
    m ∈ freqs F N ↔ (1 ≤ m ∧ m ≤ N) ∧ ((m : ℤ) ∈ F ∨ -(m : ℤ) ∈ F) := by
  simp only [freqs, mem_filter, mem_Icc]

def Witness (F : Set ℤ) (N : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) : Prop :=
  (∀ x, 0 ≤ cosineSum (freqs F N) id a a₀ x) ∧ cosineSum (freqs F N) id a a₀ 0 = 1

def delta (F : Set ℤ) (N : ℕ) : ℝ := sInf {c | ∃ a, Witness F N c a}

theorem witness_one (F : Set ℤ) (N : ℕ) : Witness F N 1 (fun _ => 0) := by
  simp [Witness, cosineSum]

theorem le_delta {F : Set ℤ} {N : ℕ} {c : ℝ}
    (h : ∀ a₀ a, Witness F N a₀ a → c ≤ a₀) : c ≤ delta F N :=
  le_csInf ⟨1, _, witness_one F N⟩ fun a₀ ⟨a, ha⟩ => h a₀ a ha

theorem Witness.nonneg {F : Set ℤ} {N : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}
    (h : Witness F N a₀ a) : 0 ≤ a₀ := by
  by_cases hn : N = 0
  · simpa [cosineSum, freqs, hn] using h.1 0
  let _ : NeZero N := ⟨hn⟩
  have he := weighted_fourier_identity N {1} (by simp [Nat.one_le_iff_ne_zero.mpr hn])
    (freqs F N) id a (fun _ hm => (mem_freqs.mp hm).1.2)
    (by
      intro x hx y hy m hm
      simp only [mem_singleton] at hx hy
      have := (mem_freqs.mp hm).1.1
      simp only [id_eq]
      omega) a₀
  have hu := sum_nonneg (s := univ) (fun (j : ZMod (2 * N)) _ => mul_nonneg
    (h.1 (j.val / ((2 * N : ℕ) : ℝ))) (Complex.normSq_nonneg (indicatorSum {1} j)))
  unfold cosineSum at hu
  rw [he, card_singleton, Nat.cast_one, mul_one] at hu
  exact nonneg_of_mul_nonneg_right hu (by positivity)

theorem delta_le {F : Set ℤ} {N : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}
    (h : Witness F N a₀ a) : delta F N ≤ a₀ :=
  csInf_le ⟨0, fun _ ⟨_, hw⟩ => Witness.nonneg hw⟩ ⟨a,h⟩

def Avoids (F : Set ℤ) (A : Finset ℕ) := ∀ x ∈ A, ∀ y ∈ A, (x : ℤ) - y ∉ F

def candidates (F : Set ℤ) (N : ℕ) := (Icc 1 N).powerset.filter (Avoids F)

def D (F : Set ℤ) (N : ℕ) := (candidates F N).sup card

theorem mem_candidates {F : Set ℤ} {N : ℕ} {A : Finset ℕ} :
    A ∈ candidates F N ↔ A ⊆ Icc 1 N ∧ Avoids F A := by
  simp [candidates]

theorem max_avoiding (F : Set ℤ) (N : ℕ) :
    ∃ A ∈ candidates F N, A.card = D F N := by
  have he : ∅ ∈ candidates F N := mem_candidates.mpr ⟨empty_subset _, by simp [Avoids]⟩
  obtain ⟨A,hA,h⟩ := exists_mem_eq_sup (s := candidates F N) ⟨∅,he⟩ card
  exact ⟨A,hA,h.symm⟩

/-- Lemma 1.1, including the infimum and maximum steps. -/
theorem vdc_bound (F : Set ℤ) (N : ℕ) (hN : 0 < N) :
    (D F N : ℝ) ≤ 2 * N * delta F N := by
  let _ : NeZero N := ⟨hN.ne'⟩
  obtain ⟨A,hA,he⟩ := max_avoiding F N
  obtain ⟨hsub,hfree⟩ := mem_candidates.mp hA
  rw [← he, ← div_le_iff₀' (by positivity : 0 < 2 * (N : ℝ))]
  refine le_delta fun a₀ a hw => (div_le_iff₀' (by positivity : 0 < 2 * (N : ℝ))).2 ?_
  refine card_le_of_cosine_witness N A hsub (freqs F N) id a
    (fun _ hm => (mem_freqs.mp hm).1.2) ?_ a₀ hw.nonneg hw.1 hw.2
  intro x hx y hy m hm heq
  simp only [id_eq] at heq
  rcases (mem_freqs.mp hm).2 with hp|hn
  · exact hfree x hx y hy (by rwa [show (x : ℤ) - y = m by omega])
  · exact hfree y hy x hx (by rwa [show (y : ℤ) - x = -m by omega])

end Intersective
