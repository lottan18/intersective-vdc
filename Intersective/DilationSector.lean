import Intersective.DilationScale
import Squares.UpperConstruction

/-! # The complete averages for squares

The complete average from the bilateral Gaussian construction agrees
with the normalized sum on the progressions through zero. We use the
exact product for q ≤ V and the Section 6 error bound for q ≤ H.
-/
noncomputable section
open Real Polynomial Filter Finset
open Squares Squares.GaussAlgebra Squares.UpperConstruction
namespace Intersective.SquareDilation

def b (σ : ℝ) (d : ℕ) : ℝ := (d:ℝ)^(-σ)

theorem b_one (σ : ℝ) : b σ 1 = 1 := by simp [b]

theorem b_bound {σ : ℝ} (hs : 0 ≤ σ) (d : ℕ) (hd : 0 < d) :
    0 ≤ b σ d ∧ b σ d ≤ 1 := by
  unfold b
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  exact ⟨by positivity, rpow_le_one_of_one_le_of_nonpos hd1 (by linarith)⟩

theorem complete_eq (q a V : ℕ) [NeZero q] (σ : ℝ) :
    completeAverage q a V (b σ) = quasiC (X^2) square_intersective V σ a q := by
  unfold completeAverage gaussMean quasiC
  rw [Finset.sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [div_mul_eq_mul_div, mul_comm, residue_zero]
  refine congrArg (· / (q:ℂ)) ?_
  unfold quasiWeight mobiusWeight b
  refine congrArg (_ * ·) ?_
  unfold quadraticSum quasiT
  refine sum_congr rfl fun x _ => ?_
  simp only [Nat.cast_mul, Nat.cast_pow, Int.cast_natCast, Nat.cast_zero, zero_add,
    map_pow, aeval_X]
  ring_nf

theorem q_eq (N : ℕ) (hn : 0 < (N:ℝ)) : quasiQ 2 (log N) = (N:ℝ) := by
  norm_num [quasiQ,exp_log hn]

theorem small {c : ℝ} {N q a : ℕ} [NeZero q] (D : Cut N)
    (R : QuasiRange 2 16 c (log N) (1/32)) (ha : a.Coprime q) (hq : (q:ℝ) ≤ V N) :
    InQuarterSector (completeAverage q a ⌊V N⌋₊ (b (sigma c N))) := by
  have hn := zero_lt_one.trans_le D.hN
  have hq' : (q:ℝ) ≤ N := by
    refine hq.trans (le_trans ?_ D.hHi)
    rw [V]
    exact Real.rpow_le_self_of_one_le (le_trans (by norm_num) D.hH) (by norm_num)
  rw [complete_eq, sigma, sqrt_eq_rpow]
  have R' : QuasiRange (X^2 : ℤ[X]).natDegree 16 c (log N) (1/32) :=
    by simpa only [natDegree_X_pow]
  have e := R'.small_sector square_intersective cn (a := a) (q := q)
    (by simpa) (Nat.le_floor hq) (by simpa [q_eq N hn] using hq')
  simp only [natDegree_X_pow, Nat.cast_ofNat] at e
  exact e

theorem major {c : ℝ} {N q a : ℕ} [NeZero q] (D : Cut N)
    (R : QuasiRange 2 16 c (log N) (1/32)) (ha : a.Coprime q) (hq : (q:ℝ) ≤ H N) :
    ∃ z : ℂ, InQuarterSector z ∧
      ‖completeAverage q a ⌊V N⌋₊ (b (sigma c N)) - z‖ ≤ 2 * saving c N := by
  have hn := zero_lt_one.trans_le D.hN
  have hq' : (q:ℝ) ≤ N := hq.trans D.hHi
  have R' : QuasiRange (X^2 : ℤ[X]).natDegree 16 c (log N) (1/32) :=
    by simpa only [natDegree_X_pow]
  have e := R'.complete square_intersective cn (a := a) (q := q) (by simpa)
    (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))) hq') D.vlog D.vpos
  norm_num only [natDegree_X_pow,Nat.cast_ofNat,leadingCoeff_X_pow,Int.natAbs_one,
    Nat.cast_one, one_mul, q_eq N hn, show (2:ℝ)*2 = 4 by norm_num, ← sqrt_eq_rpow] at e
  obtain ⟨Z,z,hZ,hz,he⟩ := e
  refine ⟨z,hz,?_⟩
  rw [complete_eq, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ Z _).trans
    (add_le_add (hZ.trans (D.exponent R.hc).1) (he.trans (D.exponent R.hc).2))

end Intersective.SquareDilation
