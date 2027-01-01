import Intersective.PrimeWeights

/-! # Section 10.1. Why the divisor totals are forced

Eliminating S₀ gives total one on multiples of each prime up to V.
Requiring multiplicativity then gives one on every squarefree divisor.
All the other totals vanish term by term. This determines λ uniquely
on the entire range of summation.
-/
noncomputable section
open Finset ArithmeticFunction
namespace Intersective.Shifted

def total (V : ℕ) (l : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ v ∈ Icc 1 V with d ∣ v, l v

theorem forced_totals {V : ℕ} {l : ℕ → ℝ} (h₁ : ∑ v ∈ Icc 1 V, l v = 1)
    (hs : ∀ v ∈ Icc 1 V, ¬Squarefree v → l v = 0)
    (hp : ∀ s : ℕ, s.Prime → s ≤ V → total V l s = 1)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ V → a.Coprime b →
      total V l (a*b) = total V l a * total V l b)
    (d : ℕ) (hd : d ∈ Icc 1 V) : total V l d = b d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨hd0,hdV⟩ := mem_Icc.mp hd
    by_cases hd : Squarefree d
    · rw [b,ite_eq_left hd]
      by_cases he : d = 1
      · simpa [total,he] using h₁
      obtain ⟨p,hpr,hpd⟩ := Nat.exists_prime_and_dvd he
      have hpV := (Nat.le_of_dvd hd0 hpd).trans hdV
      have ht := Nat.mul_div_cancel' hpd
      have hlt := Nat.div_lt_self (show 0 < d from hd0) hpr.one_lt
      have hpos := Nat.div_pos (Nat.le_of_dvd hd0 hpd) hpr.pos
      have hc := Nat.coprime_of_squarefree_mul (show Squarefree (p * (d/p)) by rwa [ht])
      have hs' := hd.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
      have h := hm p (d/p) hpr.pos hpos (ht.le.trans hdV) hc
      rw [ht,hp p hpr hpV,one_mul,ih _ hlt (mem_Icc.mpr ⟨hpos,hlt.le.trans hdV⟩),
        b,ite_eq_left hs'] at h
      exact h
    · rw [b,ite_eq_right hd]
      refine sum_eq_zero fun v hv => hs v (mem_filter.mp hv).1 ?_
      exact fun h => hd (h.squarefree_of_dvd (mem_filter.mp hv).2)

/-- Descending from V, the equation at d determines l_d after the
proper multiples of d have been treated. -/
theorem total_injective {V : ℕ} {l u : ℕ → ℝ}
    (h : ∀ d ∈ Icc 1 V, total V l d = total V u d) :
    ∀ d ∈ Icc 1 V, l d = u d := by
  suffices ∀ k : ℕ, ∀ d ∈ Icc 1 V, V-d = k → l d = u d by
    exact fun d hd => this _ d hd rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro d hd he
    let s := (Icc 1 V).filter (d ∣ ·)
    have hmem : d ∈ s := mem_filter.mpr ⟨hd,dvd_refl d⟩
    have ht : ∑ v ∈ s, l v = ∑ v ∈ s, u v := h d hd
    have ho : ∑ v ∈ s.erase d, l v = ∑ v ∈ s.erase d, u v := by
      refine sum_congr rfl fun v hv => ?_
      obtain ⟨hne,hv'⟩ := mem_erase.mp hv
      obtain ⟨hv'',hdv⟩ := mem_filter.mp hv'
      obtain ⟨h1,hV⟩ := mem_Icc.mp hv''
      have := Nat.le_of_dvd h1 hdv
      exact ih (V-v) (by omega) v hv'' rfl
    rw [← add_sum_erase s l hmem,← add_sum_erase s u hmem,ho] at ht
    exact add_right_cancel ht

theorem forced_weights {V : ℕ} {l : ℕ → ℝ} (h₁ : ∑ v ∈ Icc 1 V, l v = 1)
    (hs : ∀ v ∈ Icc 1 V, ¬Squarefree v → l v = 0)
    (hp : ∀ s : ℕ, s.Prime → s ≤ V → total V l s = 1)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → a*b ≤ V → a.Coprime b →
      total V l (a*b) = total V l a * total V l b) :
    (∀ d ∈ Icc 1 V, total V l d = (moebius d : ℝ)^2) ∧
      ∀ v ∈ Icc 1 V, l v = weight V v := by
  have ht := forced_totals h₁ hs hp hm
  refine ⟨fun d hd => (ht d hd).trans (b_eq d),total_injective ?_⟩
  exact fun d hd => (ht d hd).trans (divisorWeight_sum V b hd).symm

end Intersective.Shifted
