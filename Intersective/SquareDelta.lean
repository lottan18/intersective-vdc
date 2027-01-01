import Intersective.SquareLower
import Intersective.ValueCount
import Intersective.Witness

/-! The square theorem in the δ notation of §1. -/
open Polynomial Finset Filter Real
namespace Intersective

theorem square_freqs (N : ℕ) :
    freqs (values (X^2)) N = (Icc 1 (Nat.sqrt N)).image (fun n => n^2) := by
  ext m
  rw [mem_freqs, mem_image]
  constructor
  · rintro ⟨⟨hm,hN⟩, ⟨_,n,hn,he⟩ | ⟨_,n,hn,he⟩⟩
    · simp only [eval_pow, eval_X] at he
      have he' : n^2 = m := by exact_mod_cast he
      exact ⟨n,mem_Icc.mpr ⟨hn,Nat.le_sqrt'.mpr (he'.trans_le hN)⟩,he'⟩
    · simp only [eval_pow, eval_X] at he
      have := sq_nonneg (n : ℤ)
      omega
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    have hn0 : 0 < n := h1
    exact ⟨⟨one_le_pow₀ h1, Nat.le_sqrt'.mp h2⟩,Or.inl ⟨by positivity,n,hn0,by simp⟩⟩

theorem square_delta :
    ∀ᶠ N : ℕ in atTop, exp (-100 * √(log N) * log (log N)) ≤ delta (values (X^2)) N := by
  filter_upwards [square_lower] with N hN
  apply le_delta
  intro a₀ a hw
  have he (x : ℝ) : cosineSum (freqs (values (X^2)) N) id a a₀ x =
      Squares.squarePolynomial (Nat.sqrt N) a₀ (fun n => a (n^2)) x := by
    have hin : Set.InjOn (fun n : ℕ => n^2) ↑(Icc 1 (Nat.sqrt N)) := by
      intro x _ y _ h
      dsimp only at h
      nlinarith
    rw [square_freqs, cosineSum, sum_image hin]
    simp [Squares.squarePolynomial]
  exact hN a₀ (fun n => a (n^2)) ⟨fun x => by rw [← he]; exact hw.1 x, by rw [← he]; exact hw.2⟩

end Intersective
