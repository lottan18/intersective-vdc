import Intersective.ShiftArithmetic
import Intersective.ShiftFourier
import Intersective.ShiftNumeric

/-! # Theorem 6 · A lower bound for shifted primes

Section 10.2. Each squarefree denominator gives a Ramanujan identity.
Sum it over denominators up to the square root, then use the separated
kernel estimate and the nonnegativity of the witness. No GRH is needed.
-/
noncomputable section
open Finset Real
namespace Intersective
open Shifted

private theorem shifted_support {n N : ℕ}
    (hn : n ∈ freqs {z | ∃ p : ℕ, p.Prime ∧ z = (p:ℤ)-1} N) : (n+1).Prime := by
  obtain ⟨⟨hn1,_⟩,h⟩ := mem_freqs.mp hn
  rcases h with ⟨p,hp,he⟩ | ⟨p,hp,he⟩
  · exact (show p = n+1 by omega) ▸ hp
  · have := hp.two_le
    omega

theorem shifted_lower_explicit (N : ℕ) (hN : 0 < N) :
    (1:ℝ) / 128 / (√(N:ℝ) * Real.log (2 * N : ℝ)) ≤
      delta {z | ∃ p : ℕ, p.Prime ∧ z = (p:ℤ)-1} N := by
  apply le_delta
  intro c a hw
  apply shift_numeric hN hw.nonneg
  let Q := Nat.sqrt N
  let F : Set ℤ := {z | ∃ p : ℕ, p.Prime ∧ z = (p:ℤ)-1}
  have hsum : ∑ n ∈ freqs F N, a n = 1 - c := by
    have he : c + ∑ n ∈ freqs F N, a n = 1 := by
      simpa [cosineSum, F] using hw.2
    linarith
  have hsep : ∀ i ∈ farey Q, ∀ j ∈ farey Q, i ≠ j → ∀ k : ℤ,
      1 / (N : ℝ) ≤ |frac i - frac j - (k : ℝ)| :=
    fun _ hi _ hj hne => farey_sep (Nat.sqrt_le N) hi hj hne
  have h := shifted_arithmetic Q (freqs F N) a (2 * c)
    (mul_nonneg (by norm_num) hw.nonneg) (fun _ hn => shifted_support hn)
    (fun _ hn => sharp_coefficient hw hn)
  rw [hsum] at h
  exact h.trans (add_le_add (WitnessFourier.sample_le hw hN (farey Q) frac hsep) le_rfl)

/-- Theorem 6. A single absolute constant works for every positive N. -/
theorem Paper.theorem_6 :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      c / (√(N:ℝ) * Real.log (2 * N : ℝ)) ≤
        delta {z | ∃ p : ℕ, p.Prime ∧ z = (p:ℤ)-1} N :=
  ⟨1/128, by norm_num, shifted_lower_explicit⟩

end Intersective
