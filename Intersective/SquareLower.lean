import Intersective.SquarePrimes
import Intersective.SquareLoss
import Intersective.Walk
import Intersective.LocalWeights
import Squares.Polynomial

/-! Section 9. The square lower bound with y = 4 log X, uniform jumps
modulo each prime, and the direct extension F of the Poisson average. -/
open Finset Real Filter Squares Squares.LowerAnalytic Squares.LowerBound
noncomputable section
namespace Intersective

lemma square_eq_cosine (X : ℕ) (a : ℕ → ℝ) (a₀ x : ℝ) :
    cosineSum (Icc 1 X) (fun n => n ^ 2) a a₀ x = squarePolynomial X a₀ a x := by
  simp [cosineSum, squarePolynomial]

theorem square_sector {X : ℕ} {a : ℕ → ℝ} {a₀ : ℝ} (hP : IsSquareWitness X a₀ a)
    {y : ℝ} (hy : 0 ≤ y) (z : ℂ) (hz : √y * |z.im| < z.re) :
    0 < (exponentialPolynomial (Icc 1 X) a (missing (squarePrimes y)) a₀ z).re := by
  let P := squarePrimes y
  let _ : ∀ i : ↥P, Fact i.val.Prime := fun i => ⟨(mem_squarePrimes.mp i.property).2.1⟩
  let w (i : ↥P) := wt i.val z.re z.im
  have hsec (i : ↥P) : √(i.val : ℝ) * |z.im| ≤ z.re := by
    have hi : (i.val : ℝ) ≤ y :=
      (Nat.le_floor_iff hy).mp (mem_squarePrimes.mp i.property).1
    exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hi) (abs_nonneg _)).trans hz.le
  have he := grid_transform P (Icc 1 X) (fun n => n ^ 2) z w (by
    intro n _ i
    simpa only [Nat.cast_pow, Complex.re_add_im, w] using
      wt_square i.val (mem_squarePrimes.mp i.property).2.2 z.re z.im n)
  have h := product_average_atom w (posFrac P) (Icc 1 X) (fun n => n ^ 2) a (missing P) a₀ z
    (fun i => wt_sum _ (mem_squarePrimes.mp i.property).2.2 _ _) he
    (fun i => wt_nonneg _ _ _ (hsec i)) (fun x => by rw [square_eq_cosine]; exact hP.1 x)
    (fun _ => 0) (by simp [posFrac])
  rw [square_eq_cosine, hP.2, mul_one] at h
  exact lt_of_lt_of_le (prod_pos fun i _ => wt_zero_pos _ _ _ (hsec i)) h

theorem square_finite {X : ℕ} (hX : 0 < X) {y : ℝ} (hy : 0 ≤ y)
    (hQ : X < ∏ p ∈ squarePrimes y, p)
    (hs : 1 ≤ log (2 * (X : ℝ))) {a₀ : ℝ} {a : ℕ → ℝ} (hP : IsSquareWitness X a₀ a) :
    exp (-1 - 2 * √(1+y) * log ((squarePrimes y).card * log (2 * (X : ℝ)))) / 2 ≤ a₀ := by
  let P := squarePrimes y
  let S := Icc 1 X
  let F := exponentialPolynomial S a (missing P) a₀
  have hp (p : ℕ) (h : p ∈ P) := (mem_squarePrimes.mp h).2.1
  let _ : ∀ i : ↥P, Fact i.val.Prime := fun i => ⟨hp _ i.property⟩
  have hK : 0 < P.card := by
    by_contra! h
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    change X < ∏ p ∈ P, p at hQ
    rw [he, prod_empty] at hQ
    omega
  let s := log (2 * (X : ℝ))
  let s₀ := 1 / (P.card : ℝ)
  have hs₀ : 0 < s₀ := by unfold s₀; positivity
  have hle : s₀ ≤ s := le_trans (one_div_le_one_div_of_le zero_lt_one
    (show (1 : ℝ) ≤ P.card by exact_mod_cast hK)) (by simpa [s] using hs)
  have hearly : exp (-1) ≤ (F s₀).re := by
    have h := no_jump P S (fun n => n^2) a a₀
      (fun x => by rw [square_eq_cosine]; exact hP.1 x)
      (fun n _ i => ⟨(hp _ i.property).dvd_of_dvd_pow, fun hd => dvd_pow hd (by decide)⟩) hK
    rw [square_eq_cosine, hP.2, mul_one] at h
    exact h
  have hlate : (F s).re ≤ 2 * a₀ := by
    unfold F
    rw [exponentialPolynomial_real]
    apply average_le_two_constant_of_small_tail _ _ _ _ 1 _ (witness_constant_nonneg hP)
      (hs₀.trans_le hle).le (fun n hn => witness_coefficient_bound hP hn)
    · intro n hn
      exact missing_ge_one hp (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans_lt hQ)
    · simp only [Nat.card_Icc, Nat.add_sub_cancel, s, neg_one_mul, exp_neg,
        exp_log (show 0 < 2 * (X : ℝ) by positivity)]
      exact (mul_inv_cancel₀ (by positivity)).le
  have hc := sector_comparison (exponentialPolynomial_differentiable S a (missing P) a₀)
    (exponentialPolynomial_ofReal S a (missing P) a₀) hy (square_sector hP hy) hs₀ hle
  rw [mul_comm] at hc
  exact conditional_harnack_transfer_exponential a₀ (F s₀).re (F s).re P.card s _
    (by positivity) (hs₀.trans_le hle) hearly hc hlate

/-- The unnumbered theorem of §10, with the absolute constant 100. -/
theorem square_lower :
    ∀ᶠ N : ℕ in atTop, ∀ (a₀ : ℝ) (a : ℕ → ℝ), IsSquareWitness (Nat.sqrt N) a₀ a →
      exp (-100 * √(log N) * log (log N)) ≤ a₀ := by
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n * n)] with N hN
    exact Nat.le_sqrt.mpr hN
  filter_upwards [hsqrt.eventually squarePrimes_product, square_loss, hsqrt.eventually_gt_atTop 0]
    with N hQ hL hX
  let y := 4 * log (Nat.sqrt N : ℝ)
  let P := squarePrimes y
  obtain ⟨hy, hs, hL⟩ := hL
  have hK : 1 ≤ P.card := by
    by_contra! h
    have he := card_eq_zero.mp (by omega : P.card = 0)
    change Nat.sqrt N < ∏ p ∈ P, p at hQ
    rw [he, prod_empty] at hQ
    omega
  have hKy : (P.card : ℝ) ≤ y := by
    apply (Nat.le_floor_iff hy).mp
    have sub : P ⊆ Icc 1 ⌊y⌋₊ := fun p h =>
      mem_Icc.mpr ⟨(mem_squarePrimes.mp h).2.1.pos, (mem_squarePrimes.mp h).1⟩
    simpa [Nat.card_Icc] using card_le_card sub
  exact fun _ _ hw => (hL P.card hK hKy).trans (square_finite hX hy hQ hs hw)

end Intersective
