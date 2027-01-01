import Intersective.SharpJump
import Intersective.SharpRate
import Intersective.RetainedDigits

/-! # A single sector for all primes and levels

At level j the jump first randomizes uniformly modulo p^j. Then it either
stops, taking the tilted next digit, or continues with the next level.
At the depth cutoff we keep the uniform grid. On retained frequencies the
generator for prime p therefore has symbol -rate(p,m,1,n) z. -/
noncomputable section
open Finset Real Polynomial Squares.LowerAnalytic
open scoped Classical
namespace Intersective.Sharp
open Retained

variable {h : ℤ[X]} {R : ℕ}

section Local
variable {p : ℕ} [Fact p.Prime]

theorem level_char (hd : DigitProperties h R p) {n j : ℕ} (hj : 1 ≤ j)
    (hn : n = 0 ∨ (n:ℤ) ∈ allValues h ∨ -(n:ℤ) ∈ allValues h)
    (hdv : p^j ∣ n) (z : ℂ) :
    (∑ a : ZMod p, (tilt (sign hd) z a : ℂ) * phase (allValues h) n (point j p a)) =
      if p^(j+1) ∣ n then (z.re:ℂ) else 2 * ((z.re:ℂ) - z) := by
  by_cases hplus : (n:ℤ) ∈ allValues h
  · simp only [phase,hplus,ite_true,wave_point hdv]
    simpa only [digit_zero hdv] using
      tilt_char (sign hd) z ((n / p^j : ℕ) : ZMod p)
        (fun hu => sign_one hd (first_plus hj hplus hdv hu))
  · have hs : -((n / p^j : ℕ) : ZMod p) ≠ 0 →
        (sign hd).φ (-((n / p^j : ℕ) : ZMod p)) = 1 := by
      intro hu
      obtain rfl | hm := hn
      · simp at hu
      exact sign_one hd (first_minus hj (hm.resolve_left hplus) hdv hu)
    have he := tilt_char (sign hd) z _ hs
    rw [wt_transform_neg] at he
    simpa only [phase,ite_eq_right hplus,wave_point hdv,map_sum,map_mul,Complex.conj_ofReal,
      neg_eq_zero,digit_zero hdv] using he

/-- Unnormalised positive jump law from a single prime, with the uniform
grid killing frequencies which do not reach this level. -/
theorem local_pos {S : Finset ℕ} (hR : 0 < R) (hd : DigitProperties h R p)
    (hS : ∀ n ∈ S, n = 0 ∨ (n:ℤ) ∈ allValues h ∨ -(n:ℤ) ∈ allValues h)
    (z : ℂ) (hz : 2 * √((R:ℝ)*p) * |z.im| ≤ z.re) (m j : ℕ) (hj : 1 ≤ j) :
    Positive (allValues h) S
      (fun n => if p^j ∣ n then (z.re:ℂ) - (rate p m j n:ℂ) * z else 0) := by
  have hz0 : 0 ≤ z.re := (by positivity : 0 ≤ 2 * √((R:ℝ)*p) * |z.im|).trans hz
  induction m generalizing j with
  | zero =>
    refine ((Positive.grid (p^j)).scale hz0).congr ?_
    intro n _
    simp [rate,mul_ite]
  | succ m ih =>
    have hlevel := (Positive.grid (F := allValues h) (S := S) (p^j)).mul
      (Positive.average (point j p) (tilt (sign hd) z) (tilt_nonneg (sign hd) hR z hz))
    refine ((hlevel.add (ih (j+1) (by omega))).scale (by norm_num : (0:ℝ) ≤ 1/2)).congr ?_
    intro n hn
    by_cases hv : p^j ∣ n
    · rw [ite_eq_left hv,one_mul,level_char hd hj (hS n hn) hv,ite_eq_left hv,rate]
      by_cases hu : p^(j+1) ∣ n <;> simp [hu]
      ring
    · have hu : ¬ p^(j+1) ∣ n := fun h' => hv ((pow_dvd_pow p (by omega)).trans h')
      simp [hv,hu]

end Local

theorem global_atom {P : Finset ℕ} {Q N : ℕ} {y : ℝ} {a : ℕ → ℝ} {a₀ : ℝ}
    (hR : 0 < R) (hQ : Q = ∏ p ∈ P, p) (hp : ∀ p ∈ P, p.Prime)
    (hy : ∀ p ∈ P, (p:ℝ) ≤ y) (hd : ∀ p ∈ P, DigitProperties h R p)
    (hP : ∀ x, 0 ≤ retained (freqs (allValues h) N) Q 1 a a₀ x)
    (m : ℕ) (z : ℂ) (hz : √(4*(R:ℝ)*y) * |z.im| < z.re) :
    exp (-(P.card*z.re)) * retained (freqs (allValues h) N) Q 1 a a₀ 0 ≤
      (exponentialPolynomial (support (freqs (allValues h) N) Q 1) a
        (fun n => ∑ p ∈ P, rate p m 1 n) a₀ z).re := by
  let S := support (freqs (allValues h) N) Q 1
  have hS (n) (hn : n ∈ insert 0 S) :
      n = 0 ∨ (n:ℤ) ∈ allValues h ∨ -(n:ℤ) ∈ allValues h := by
    rcases mem_insert.mp hn with h0 | hs
    · exact Or.inl h0
    · exact Or.inr (mem_freqs.mp (mem_support.mp hs).1).2
  refine atom (F := allValues h) (S := S) ?_ (by simp) ?_ hP
  · intro h0
    exact Nat.not_succ_le_zero 0 (mem_freqs.mp (mem_support.mp h0).1).1.1
  let g (p n : ℕ) : ℂ := if p^1 ∣ n then (z.re:ℂ) - (rate p m 1 n:ℂ) * z else 0
  have hg (p) (hm : p ∈ P) : Positive (allValues h) (insert 0 S) (g p) := by
    let _ : Fact p.Prime := ⟨hp p hm⟩
    have hb : 2 * √((R:ℝ)*p) ≤ √(4*(R:ℝ)*y) := by
      apply le_sqrt_of_sq_le
      rw [mul_pow,sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (hy p hm) (Nat.cast_nonneg R : (0:ℝ) ≤ R)]
    exact local_pos hR (hd p hm) hS z
      ((mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans hz.le) m 1 le_rfl
  refine (Positive.sum P g hg).congr ?_
  intro n hn
  have hdv (p) (hm : p ∈ P) : p^1 ∣ n := by
    rcases mem_insert.mp hn with rfl | hs
    · exact dvd_zero _
    · exact local_dvd hQ (mem_support.mp hs).2 ⟨p,hm⟩
  rw [sum_congr rfl (fun p hm => ite_eq_left (hdv p hm) :
      ∀ p ∈ P, g p n = (z.re:ℂ) - (rate p m 1 n:ℂ) * z),
    sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,Complex.ofReal_sum]
  push_cast
  rfl

end Intersective.Sharp
