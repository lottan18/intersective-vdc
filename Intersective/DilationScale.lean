import Intersective.SmallSector
import Intersective.QuasiCN

/-! # Section 3. The square cutoffs

Here N bounds the frequencies. In particular H = √N / log N, and
the dilation sum ends at the integer part of H^(1/8).
-/
noncomputable section
open Real Polynomial Filter
namespace Intersective.SquareDilation

def H (N : ℕ) : ℝ := √(N:ℝ) / log N

def V (N : ℕ) : ℝ := (H N) ^ (1/8:ℝ)

def sigma (c : ℝ) (N : ℕ) : ℝ := c / √(log N)

def saving (c : ℝ) (N : ℕ) : ℝ := exp (-c / 64 * √(log N))

structure Cut (N : ℕ) : Prop where
  hN : 1 ≤ (N:ℝ)
  hL : 2 ≤ log N
  hH : 2 ≤ H N
  hHi : H N ≤ (N:ℝ)
  hLo : log N / 4 ≤ log (H N)

theorem logN : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem sqrt_le_self {x : ℝ} (hx : 1 ≤ x) : √x ≤ x :=
  (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩

theorem eventually_cut : ∀ᶠ N in atTop, Cut N := by
  filter_upwards [eventually_ge_atTop 1, logN.eventually_ge_atTop 4,
    logN.eventually (Real.isLittleO_log_id_atTop.def (by norm_num : (0:ℝ) < 1/4))]
    with N hN hl hr
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith
  have hl0 : 0 < log N := by linarith
  have hl1 : 1 ≤ log N := by linarith
  have hp : 0 < H N := div_pos (sqrt_pos_of_pos hn0) hl0
  have hx : log N / 4 ≤ log (H N) := by
    simp only [id_eq, norm_eq_abs, abs_of_nonneg hl0.le, abs_of_nonneg (log_nonneg hl1)] at hr
    rw [H, log_div (sqrt_pos_of_pos hn0).ne' hl0.ne', log_sqrt hn0.le]
    linarith
  have hH : 2 ≤ H N := by
    apply (Real.log_le_log_iff (by norm_num : (0:ℝ) < 2) hp).mp
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨hn,by linarith,hH,?_,hx⟩
  exact (div_le_self (sqrt_nonneg _) hl1).trans (sqrt_le_self hn)

namespace Cut
variable {N : ℕ} (D : Cut N)
include D

theorem pos : 0 < H N := lt_of_lt_of_le (by norm_num) D.hH

theorem one : 1 ≤ V N :=
  Real.one_le_rpow (le_trans (by norm_num) D.hH) (by norm_num)

theorem vpos : 0 < V N := zero_lt_one.trans_le D.one

theorem vlog : 1/32 * log N ≤ log (V N) := by
  rw [V, log_rpow D.pos]
  linarith [D.hLo]

theorem tail : exp (-(N:ℝ)/(2*(H N)^2)) ≤ (N:ℝ)⁻¹ := by
  have hn : 0 < (N:ℝ) := zero_lt_one.trans_le D.hN
  have hl : 0 < log N := lt_of_lt_of_le (by norm_num) D.hL
  have heq : -(N:ℝ)/(2*(H N)^2) = -(log N)^2/2 := by
    rw [H, div_pow, sq_sqrt hn.le]
    field_simp
  calc
    _ = exp (-(log N)^2/2) := by rw [heq]
    _ ≤ exp (-log N) := by rw [exp_le_exp]; nlinarith [D.hL]
    _ = _ := by rw [exp_neg,exp_log hn]

theorem exponent {c : ℝ} (hc : 0 < c) :
    (V N)^(-(sigma c N / 2)) ≤ saving c N ∧
    (N:ℝ)^(-(sigma c N / 4)) ≤ saving c N := by
  have hl : 0 < log N := lt_of_lt_of_le (by norm_num) D.hL
  have hs : 0 < sigma c N := div_pos hc (sqrt_pos_of_pos hl)
  have he : -c/64 * √(log N) = (1/32 * log N) * -(sigma c N / 2) := by
    unfold sigma
    have ht := sqrt_pos_of_pos hl
    field_simp
    nlinarith [congrArg (fun x : ℝ => c*x) (sq_sqrt hl.le)]
  rw [saving, he, rpow_def_of_pos D.vpos, rpow_def_of_pos (zero_lt_one.trans_le D.hN),
    exp_le_exp, exp_le_exp]
  exact ⟨mul_le_mul_of_nonpos_right D.vlog (by linarith),
    by nlinarith [mul_pos hl hs]⟩

theorem negative_quarter {c : ℝ} (hc : c ≤ 1) :
    H N ^ (-(1/4):ℝ) ≤ saving c N := by
  have hl : 1 ≤ log N := le_trans (by norm_num) D.hL
  rw [saving, rpow_def_of_pos D.pos, exp_le_exp]
  nlinarith [D.hLo, sqrt_nonneg (log N), sqrt_le_self hl]

end Cut

theorem decay {c : ℝ} (hc : 0 < c) : Tendsto (saving c) atTop (nhds 0) := by
  have ht : Tendsto (fun N : ℕ => √(log N)) atTop atTop := tendsto_sqrt_atTop.comp logN
  exact tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (by linarith : -c/64 < 0))

theorem square_intersective : Counting.IsIntersective (X^2) :=
  fun _ _ => ⟨0, by simp⟩

theorem residue_zero (v : ℕ) : quasiResidue (X^2) square_intersective v = 0 := by
  have ht : quasiTuple (X^2) square_intersective v = 0 := by
    funext i
    let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    have h := quasiRoot_eval (X^2) square_intersective i.val
    simp only [map_pow, aeval_X, sq_eq_zero_iff] at h
    simp [quasiTuple,h]
  simp [quasiResidue,ht]

theorem cn : ChenNechaev (X^2 : ℤ[X]).natDegree 16 := by
  rw [natDegree_X_pow]
  have h : ChenNechaev 2 (((2:ℕ):ℝ) * max (((2:ℕ):ℝ)+1) (((2:ℕ):ℝ)^3)) :=
    chenNechaev (by decide)
  norm_num at h
  exact @h

end Intersective.SquareDilation
