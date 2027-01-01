import Intersective.SharpSector
import Intersective.SharpCoefficient
import Intersective.SharpLate
import Intersective.RetainedIteration

/-! # One Harnack comparison for the whole walk -/
noncomputable section
open Finset Real Polynomial Squares.LowerAnalytic
namespace Intersective.Sharp
open Retained

/-- Project once to multiples of Q. The simultaneous walk has a zero-step
contribution at time 1/K. At the later time every nonconstant frequency
has decayed, so the comparison costs just one power of the time ratio. -/
theorem comparison {h : ℤ[X]} {R : ℕ} (hR : 0 < R)
    {P : Finset ℕ} {Q N m : ℕ} {y : ℝ} {a : ℕ → ℝ} {a₀ : ℝ}
    (hQ : Q = ∏ p ∈ P, p) (hp : ∀ p ∈ P, p.Prime)
    (hPy : ∀ p ∈ P, (p:ℝ) ≤ y) (hd : ∀ p ∈ P, DigitProperties h R p)
    (hK : 1 ≤ P.card) (hN : 0 < N) (hlog : 1 ≤ log (2*(N:ℝ))) (hl : N < Q^m)
    (hw : Witness (allValues h) N a₀ a) :
    exp (-1) / Q * (((1 : ℝ) / P.card) / ((2:ℝ)^m * log (2*(N:ℝ)))) ^
      (2 * √(1 + 4*(R:ℝ) * y)) / 2 ≤ a₀ := by
  let _ : ∀ i : ↥P, Fact i.val.Prime := fun i => ⟨hp _ i.property⟩
  have hQ0 : 0 < Q := by rw [hQ]; exact prod_pos fun p hm => (hp p hm).pos
  let _ : NeZero Q := ⟨hQ0.ne'⟩
  have hy : 0 ≤ y := by
    obtain ⟨p,hm⟩ := card_pos.mp hK
    exact (Nat.cast_nonneg p).trans (hPy p hm)
  let s := (2:ℝ)^m * log (2*(N:ℝ))
  let s₀ := 1 / (P.card:ℝ)
  have hK0 : (0:ℝ) < P.card := by exact_mod_cast (show 0 < P.card from hK)
  have hs₀ : 0 < s₀ := by unfold s₀; positivity
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hlog
  have hle : s₀ ≤ s := (one_div_le_one_div_of_le zero_lt_one
    (by exact_mod_cast hK : (1:ℝ) ≤ P.card)).trans (by simpa using hs)
  have hs' : 0 < s := hs₀.trans_le hle
  let S := support (freqs (allValues h) N) Q 1
  let M (n : ℕ) := ∑ p ∈ P, rate p m 1 n
  let F := exponentialPolynomial S a M a₀
  have hP := nonnegative hQ hw.1 1
  have h₀ := crude hw hQ 1
  rw [pow_one] at h₀
  have hpos := lt_of_lt_of_le (by positivity : 0 < 1 / (Q:ℝ)) h₀
  have hatom := global_atom hR hQ hp hPy hd hP m
  have hsec (z : ℂ) (hz : √(4*(R:ℝ)*y) * |z.im| < z.re) : 0 < (F z).re :=
    lt_of_lt_of_le (mul_pos (exp_pos _) hpos) (hatom z hz)
  have hearly : exp (-1) / Q ≤ (F s₀).re := by
    have he := hatom s₀ (by simp [hs₀])
    rw [Complex.ofReal_re, show (P.card:ℝ) * s₀ = 1 by unfold s₀; field_simp] at he
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left h₀ (exp_pos _).le).trans he
  have hc := sector_comparison
    (exponentialPolynomial_differentiable S a M a₀) (exponentialPolynomial_ofReal S a M a₀)
    (by positivity : 0 ≤ 4*(R:ℝ)*y) hsec hs₀ hle
  have hS : S ⊆ Icc 1 N := fun _ hn => mem_Icc.mpr (mem_freqs.mp (mem_support.mp hn).1).1
  have hlate : (F s).re ≤ 2 * a₀ :=
    Sharp.late hp hN (m := m) (by rwa [← hQ]) hS hw.nonneg
      (fun _ hn => sharp_coefficient hw (mem_support.mp hn).1)
  have hh := (mul_le_mul_of_nonneg_right hearly
    (rpow_nonneg (by positivity : 0 ≤ s₀ / s) (2 * √(1 + 4*(R:ℝ)*y)))).trans (hc.trans hlate)
  rwa [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm a₀]

end Intersective.Sharp
