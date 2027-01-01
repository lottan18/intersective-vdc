import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Round
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Ring.GeomSum

/-! # The Dirichlet kernel on separated frequencies

For points spaced at least 1/N apart modulo one, the sum of the absolute
values of the one-sided Dirichlet kernel is at most 4 N log (2 N), uniformly
in the translate. On each side of the origin each interval of length 1/N
contains at most one point, so the geometric sum bound costs a harmonic sum.
-/

noncomputable section
open Finset Real

namespace Intersective

/-- The positive-frequency Dirichlet kernel for the interval [1,N]. -/
def shiftKernel (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, Complex.exp (↑(2 * π * (n : ℝ) * x : ℝ) * Complex.I)

private def unitPhase (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑(2 * π * x : ℝ))

private theorem unitPhase_norm (x : ℝ) : ‖unitPhase x‖ = 1 := by
  rw [unitPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private theorem unitPhase_period (x : ℝ) (k : ℤ) :
    unitPhase (x - k) = unitPhase x := by
  unfold unitPhase
  have he : Complex.I * ↑(2 * π * (x - k) : ℝ) =
      Complex.I * ↑(2 * π * x : ℝ) - k * (2 * (π : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

private theorem unitPhase_chord {x : ℝ} (hx : |x| ≤ 1 / 2) :
    4 * |x| ≤ ‖unitPhase x - 1‖ := by
  have hp : |π * x| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    linarith [mul_le_mul_of_nonneg_left hx pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hp
  rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_pos.ne'] at hs
  rw [unitPhase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * π * x / 2 = π * x by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

private theorem shiftKernel_trivial (N : ℕ) (x : ℝ) : ‖shiftKernel N x‖ ≤ N := by
  unfold shiftKernel
  refine (norm_sum_le _ _).trans ?_
  simp only [Complex.norm_exp_ofReal_mul_I, sum_const, nsmul_eq_mul, Nat.card_Icc]
  simp

/-- The geometric sum estimate with the distance kept on the left,
so that the statement remains true at an integral frequency. -/
private theorem shiftKernel_geometric (N : ℕ) (x : ℝ) :
    ‖shiftKernel N x‖ * (2 * |x - round x|) ≤ 1 := by
  have hs : shiftKernel N x = ∑ n ∈ Ico 1 (N + 1), unitPhase x ^ n := by
    rw [shiftKernel, Ico_add_one_right_eq_Icc]
    refine sum_congr rfl fun n _ => ?_
    rw [unitPhase, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hgeom : ‖shiftKernel N x‖ * ‖unitPhase x - 1‖ ≤ 2 := by
    rw [← norm_mul, hs, geom_sum_Ico_mul (unitPhase x) (by omega : 1 ≤ N + 1)]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_pow, unitPhase_norm, one_pow]
    norm_num
  have hchord := unitPhase_chord (abs_sub_round x)
  rw [unitPhase_period] at hchord
  linarith [mul_le_mul_of_nonneg_left hchord (norm_nonneg (shiftKernel N x))]

private def kernelBin (N : ℕ) (x : ℝ) : ℕ := ⌊(N : ℝ) * |x - round x|⌋₊

private theorem kernelBin_lt {N : ℕ} (hN : 0 < N) (x : ℝ) : kernelBin N x < N := by
  apply (Nat.floor_lt (by positivity : 0 ≤ (N : ℝ) * |x - round x|)).mpr
  exact mul_lt_of_lt_one_right (by positivity) (by linarith [abs_sub_round x])

private theorem shiftKernel_bin_bound (N : ℕ) (x : ℝ) :
    ‖shiftKernel N x‖ ≤ (N : ℝ) / (kernelBin N x + 1 : ℝ) := by
  by_cases hz : kernelBin N x = 0
  · simpa [hz] using shiftKernel_trivial N x
  have h₁ : (1 : ℝ) ≤ kernelBin N x := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hf : (kernelBin N x : ℝ) ≤ N * |x - round x| := Nat.floor_le (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖shiftKernel N x‖ * (2 * |x - round x| * N) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ ≤ N := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (Nat.cast_nonneg N) (shiftKernel_geometric N x)

private theorem same_bin_dist {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hs : 0 ≤ x - round x ↔ 0 ≤ y - round y) (he : kernelBin N x = kernelBin N y) :
    |(x - round x) - (y - round y)| < 1 / (N : ℝ) := by
  have habs : |(x - round x) - (y - round y)| = abs (|x - round x| - |y - round y|) := by
    by_cases hx : 0 ≤ x - round x
    · rw [abs_of_nonneg hx, abs_of_nonneg (hs.mp hx)]
    · rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge (mt hs.mpr hx))]
      rw [show -(x - round x) - -(y - round y) = -((x - round x) - (y - round y)) by ring,
        abs_neg]
  have hx : (kernelBin N x : ℝ) ≤ N * |x - round x| := Nat.floor_le (by positivity)
  have hx' : N * |x - round x| < (kernelBin N x : ℝ) + 1 := Nat.lt_floor_add_one _
  have hy : (kernelBin N y : ℝ) ≤ N * |y - round y| := Nat.floor_le (by positivity)
  have hy' : N * |y - round y| < (kernelBin N y : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [he] at hx hx'
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [habs, lt_div_iff₀ hNr, mul_comm, ← abs_of_pos hNr, ← abs_mul, mul_sub, abs_lt]
  constructor <;> linarith

private theorem bin_sum_bound (N : ℕ) :
    (∑ j ∈ range N, (N : ℝ) / (j + 1 : ℝ)) ≤ N * (1 + log N) := by
  simp only [div_eq_mul_inv, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  have h := harmonic_le_one_add_log N
  simp only [harmonic] at h
  push_cast at h
  exact h

/-- The translated Dirichlet kernel on a family separated modulo one.
The indexing set can be arbitrary, so reduced fractions need no reindexing. -/
theorem shiftKernel_sum_le {ι : Type*} {N : ℕ} (hN : 0 < N) (S : Finset ι)
    (θ : ι → ℝ) (α : ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k : ℤ, 1 / (N : ℝ) ≤ |θ i - θ j - (k : ℝ)|) :
    ∑ i ∈ S, ‖shiftKernel N (θ i - α)‖ ≤ 4 * N * Real.log (2 * N : ℝ) := by
  classical
  let x (i : ι) := θ i - α
  let side (i : ι) := 0 ≤ x i - round (x i)
  let b (i : ι) := kernelBin N (x i)
  have hside (T : Finset ι) (hT : T ⊆ S)
      (h : ∀ i ∈ T, ∀ j ∈ T, side i ↔ side j) :
      ∑ i ∈ T, ‖shiftKernel N (x i)‖ ≤ N * (1 + log N) := by
    have hinj : Set.InjOn b ↑T := by
      intro i hi j hj he
      by_contra hij
      have hsp := hsep i (hT hi) j (hT hj) hij (round (x i) - round (x j))
      rw [Int.cast_sub, show θ i - θ j - (↑(round (x i)) - ↑(round (x j))) =
        (x i - round (x i)) - (x j - round (x j)) by unfold x; ring] at hsp
      exact (same_bin_dist hN (h i hi j hj) he).not_ge hsp
    have hsub : T.image b ⊆ range N := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (kernelBin_lt hN (x i))
    calc
      _ ≤ ∑ j ∈ T.image b, (N : ℝ) / (j + 1 : ℝ) := by
        rw [sum_image hinj]
        exact sum_le_sum fun i _ => shiftKernel_bin_bound N (x i)
      _ ≤ ∑ j ∈ range N, (N : ℝ) / (j + 1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ _ := bin_sum_bound N
  have hpos := hside (S.filter side) (filter_subset _ _) (fun _ hi _ hj =>
    iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have hneg := hside (S.filter fun i => ¬side i) (filter_subset _ _) (fun _ hi _ hj =>
    iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have hsum := add_le_add hpos hneg
  rw [sum_filter_add_sum_filter_not] at hsum
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 + log N ≤ 2 * log (2 * N : ℝ) := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_two_gt_d9, log_nonneg hNr]
  refine hsum.trans ?_
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)]

end Intersective
