import Squares.Chebyshev

/-! # Choosing the primes for the lower bound

The hypothesis supplies the lower bound for the number of good primes
in the dyadic interval. The upper bound on their log product is Chebyshev's
estimate for all primes up to y.
-/

namespace Intersective

open Finset Filter Real
open scoped Classical

noncomputable def band (B : ℕ → Prop) (y : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊y⌋₊).filter (fun p => p.Prime ∧ y / 2 < (p : ℝ) ∧ (p : ℝ) ≤ y ∧ B p)

theorem mem_band {B : ℕ → Prop} {y : ℝ} {p : ℕ} :
    p ∈ band B y ↔ p.Prime ∧ y / 2 < (p : ℝ) ∧ (p : ℝ) ≤ y ∧ B p := by
  rw [band, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_Ioc.mpr ⟨h.1.pos, Nat.le_floor h.2.2.1⟩, h⟩⟩

def DensePrimes (B : ℕ → Prop) :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ y : ℝ in atTop, d * y / Real.log y ≤ ((band B y).card : ℝ)

theorem select_primes {B : ℕ → Prop} (hd : DensePrimes B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ y : ℝ in atTop,
      let P := band B y
      let Q := ∏ p ∈ P, p
      1 ≤ P.card ∧ (P.card : ℝ) ≤ y ∧ 1 < Q ∧ 1 ≤ Real.log (2 * (Q : ℝ)) ∧
        c * y ≤ Real.log Q ∧ Real.log Q ≤ C * y := by
  obtain ⟨d, hd, hdens⟩ := hd
  refine ⟨d / 2, Real.log 4, by positivity, Real.log_pos (by norm_num), ?_⟩
  filter_upwards [hdens, eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (2 / d)]
    with y hcount hy hdy
  let P := band B y
  let Q := ∏ p ∈ P, p
  have hy₀ : 0 < y := by linarith
  have hlog : 0 < log y := log_pos (by linarith)
  have hP : 1 ≤ P.card := by
    have hpos : 0 < (P.card : ℝ) :=
      lt_of_lt_of_le (by positivity : 0 < d * y / log y) hcount
    exact_mod_cast (show 0 < P.card by exact_mod_cast hpos)
  have hPy : (P.card : ℝ) ≤ y := by
    have h := Finset.card_le_card (show P ⊆ Finset.Ioc 0 ⌊y⌋₊ from filter_subset _ _)
    simp only [Nat.card_Ioc, Nat.sub_zero] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hy₀.le)
  have hQ : 0 < Q := Finset.prod_pos fun _ hp => (mem_band.mp hp).1.pos
  have hQsum : log (Q : ℝ) = ∑ p ∈ P, log p := by
    unfold Q
    rw [Nat.cast_prod, Real.log_prod]
    exact fun p hp => Nat.cast_ne_zero.mpr (mem_band.mp hp).1.ne_zero
  have hlo : d / 2 * y ≤ log Q := by
    rw [hQsum]
    calc
      _ = d * y / log y * (log y / 2) := by field_simp
      _ ≤ P.card * (log y / 2) := mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = ∑ _p ∈ P, log y / 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P, log p := by
        refine sum_le_sum fun p hp => ?_
        have h := Real.log_le_log (by linarith : 0 < y / 2) (mem_band.mp hp).2.1.le
        rw [Real.log_div hy₀.ne' (by norm_num)] at h
        have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2) (by linarith : (2 : ℝ)^2 ≤ y)
        rw [Real.log_pow, Nat.cast_ofNat] at h₂
        linarith
  have hhi : log Q ≤ log 4 * y := by
    apply le_trans _ (Chebyshev.theta_le_log4_mul_x hy₀.le)
    rw [hQsum, Chebyshev.theta_eq_sum_primesLE]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => log_natCast_nonneg p)
    intro p hp
    obtain ⟨hprime, _, hpy, _⟩ := mem_band.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpy, hprime⟩
  have hQ₀ : (0 : ℝ) < Q := by positivity
  have hlogQ : 1 ≤ log Q := by
    have := (div_le_iff₀ hd).mp hdy
    linarith
  have hQ₁ : 1 < Q := by
    exact_mod_cast (Real.log_pos_iff hQ₀.le).mp (by linarith)
  refine ⟨hP, hPy, hQ₁, ?_, hlo, hhi⟩
  exact hlogQ.trans (Real.log_le_log hQ₀ (by linarith))

end Intersective
