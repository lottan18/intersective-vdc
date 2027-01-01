import Intersective.QuasiMinorDefs

/-! # The Vinogradov shift argument. Cauchy–Schwarz for power-sum classes

Two uses of Cauchy–Schwarz are kept separate. First we group tuples by
their low power sums before summing over shifts. Later the correlation
of two sets of power-sum classes is bounded by their common energy.
-/

noncomputable section
open Finset
open scoped ComplexConjugate

namespace Intersective.Bourgain

variable {Ω α : Type*} [Fintype Ω] [DecidableEq α]

def matchesOf (f g : Ω → α) : Finset (Ω × Ω) :=
  univ.filter fun p => f p.1 = g p.2

@[simp] theorem mem_matches {f g : Ω → α} {p : Ω × Ω} :
    p ∈ matchesOf f g ↔ f p.1 = g p.2 := by simp [matchesOf]

private theorem split_pairs {R : Type*} [Semiring R] (f g : Ω → α) (K : Finset α)
    (hf : ∀ x, f x ∈ K) (F G : Ω → R) :
    ∑ p ∈ matchesOf f g, F p.1 * G p.2 =
      ∑ a ∈ K, (∑ x with f x = a, F x) * ∑ y with g y = a, G y := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : Ω × Ω => f p.1)
    (t := K) (fun p _ => hf p.1)]
  apply sum_congr rfl
  intro a _
  have he : ((matchesOf f g).filter fun p => f p.1 = a) =
      (univ.filter fun x => f x = a) ×ˢ (univ.filter fun y => g y = a) := by
    ext p
    simp only [mem_filter, mem_matches, mem_product, mem_univ, true_and]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₂,h₁.symm.trans h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁.trans h₂.symm,h₁⟩
  rw [he, sum_product]
  simp only [sum_mul, mul_sum]
  exact sum_comm

theorem count_mixed_le (f g : Ω → α) (he : matchesOf g g = matchesOf f f) :
    #(matchesOf f g) ≤ #(matchesOf f f) := by
  let K := univ.image f ∪ univ.image g
  have hf (x : Ω) : f x ∈ K := mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  have hg (x : Ω) : g x ∈ K := mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  have count (u w : Ω → α) (hu : ∀ x, u x ∈ K) :
      #(matchesOf u w) = ∑ a ∈ K, #{x | u x = a} * #{y | w y = a} := by
    simpa using split_pairs u w K hu (fun _ => (1:ℕ)) (fun _ => (1:ℕ))
  have hh : #(matchesOf f g) ^ 2 ≤ #(matchesOf f f) * #(matchesOf g g) := by
    rw [count f g hf, count f f hf, count g g hg]
    simp only [← sq]
    exact sum_mul_sq_le_sq_mul_sq K (fun a => #{x | f x = a}) (fun a => #{y | g y = a})
  rw [he, ← sq] at hh
  by_contra! hlt
  exact (not_lt_of_ge hh) (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0))

private theorem single_shift (f : Ω → α) (F : Ω → ℂ) :
    ‖∑ x, F x‖ ^ 2 ≤ (#(univ.image f) : ℝ) *
      (∑ p ∈ matchesOf f f, F p.1 * conj (F p.2)).re := by
  let K := univ.image f
  let G (a : α) := ∑ x with f x = a, F x
  have hf (x : Ω) : f x ∈ K := mem_image_of_mem _ (mem_univ x)
  have he : ∑ a ∈ K, G a = ∑ x, F x :=
    sum_fiberwise_of_maps_to (fun x _ => hf x) _
  have hc := sum_mul_sq_le_sq_mul_sq K (fun _ => (1:ℝ)) (fun a => ‖G a‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  rw [← he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hc.trans_eq ?_)
  congr 1
  rw [split_pairs f f K hf F (fun x => conj (F x)), Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [← map_sum, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem cauchy_shifts {ι : Type*} (f : Ω → α) (H : Finset ι) (F : ι → Ω → ℂ)
    (S : ℂ) (hS : ∀ h ∈ H, ∑ x, F h x = S) :
    (#H:ℝ) * ‖S‖ ^ 2 ≤ (#(univ.image f) : ℝ) *
      ∑ p ∈ matchesOf f f, ‖∑ h ∈ H, F h p.1 * conj (F h p.2)‖ := by
  calc
    _ = ∑ h ∈ H, ‖∑ x, F h x‖ ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun h hh => by rw [hS h hh]
    _ ≤ ∑ h ∈ H, (#(univ.image f):ℝ) *
        (∑ p ∈ matchesOf f f, F h p.1 * conj (F h p.2)).re :=
      sum_le_sum fun h _ => single_shift f (F h)
    _ ≤ _ := by
      rw [← mul_sum, ← Complex.re_sum, sum_comm, Complex.re_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => Complex.re_le_norm _)
        (Nat.cast_nonneg _)

end Intersective.Bourgain
