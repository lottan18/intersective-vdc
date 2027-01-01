import Intersective.RetainedComparison
import Intersective.GeneralLower

/-! # The cost of one comparison

For R = lcm(1,…,k) the step constant is independent of h.
-/
noncomputable section
open Finset Filter Real
namespace Intersective.Retained

def stepConstant (R : ℕ) : ℝ := 2 + 8 * √(1 + (R:ℝ))

theorem stepConstant_pos (R : ℕ) : 0 < stepConstant R := by unfold stepConstant; positivity

def η (y : ℝ) (R : ℕ) := exp (-stepConstant R * √y * log y)

theorem η_pos (y : ℝ) (R : ℕ) : 0 < η y R := exp_pos _

/-- The same comparison time log(2Q) at every depth.
We use |P| ≤ y and Q ≤ y^|P|. -/
theorem η_le_loss (R : ℕ) {P : Finset ℕ} {Q : ℕ} [NeZero Q] {y : ℝ}
    (hQ : Q = ∏ p ∈ P, p) (hy : 2 ≤ y) (hlog : 1 ≤ log y)
    (hK : 1 ≤ P.card) (hKy : (P.card:ℝ) ≤ y) (hPy : ∀ p ∈ P, (p:ℝ) ≤ y)
    (hs : 1 ≤ log (2 * (Q:ℝ))) : η y R ≤ loss y R P.card Q := by
  have hy0 : 0 < y := by linarith
  have htwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hQ0 := NeZero.pos Q
  have hq : (Q:ℝ) ≤ y^P.card := by
    rw [hQ,Nat.cast_prod,← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hPy
  have hq' := log_le_log (by positivity) hq
  rw [log_pow] at hq'
  have hK1 : (1:ℝ) ≤ P.card := by exact_mod_cast hK
  have hKs := one_le_mul_of_one_le_of_one_le hK1 hs
  have htimes : (P.card:ℝ) * log (2 * (Q:ℝ)) ≤ y^4 := by
    have hu : log (2 * (Q:ℝ)) ≤ 2 * y^2 := by
      rw [log_mul (by norm_num) (by positivity)]
      have hxx := mul_le_mul hKy (log_le_self hy0.le) (by linarith) hy0.le
      nlinarith
    calc
      _ ≤ y * (2 * y^2) := mul_le_mul hKy hu (by linarith) hy0.le
      _ = 2 * y^3 := by ring
      _ ≤ y * y^3 := mul_le_mul_of_nonneg_right hy (by positivity)
      _ = y^4 := by ring
  have ht := log_le_log (by linarith) htimes
  rw [log_pow,Nat.cast_ofNat] at ht
  have hr : √(1 + (R:ℝ) * y) ≤ √(1 + (R:ℝ)) * √y := by
    rw [← sqrt_mul (by positivity)]
    exact sqrt_le_sqrt (by linarith)
  have hprod := mul_le_mul hr ht (log_nonneg hKs) (by positivity)
  have hbase := one_le_mul_of_one_le_of_one_le
    (show 1 ≤ √y from le_sqrt_of_sq_le (by norm_num; linarith)) hlog
  unfold η stepConstant loss
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp,
    log_div (by positivity) (by norm_num),log_exp]
  linarith only [hprod,hbase,htwo]

/-- Final cost at the scale y = (L log L)^(2/3). The integer m is the
first exponent with Q^m greater than N. -/
theorem total_loss (R : ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      ∀ Q m : ℕ, 1 < Q → c * lowerScale N ≤ log Q → log Q ≤ C * lowerScale N →
        Q^(m-1) ≤ N → exp (-B * lowerScale N) ≤ (η (lowerScale N) R)^(m-1) / Q := by
  have hD := stepConstant_pos R
  refine ⟨C + 2*stepConstant R / c, by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hlog).eventually_ge_atTop 1] with N hL hll
  intro Q m hQ hlo hhi hm
  let L := log N
  let y := lowerScale N
  change 1 ≤ L at hL
  change 1 ≤ log L at hll
  change c * y ≤ log Q at hlo
  change log Q ≤ C * y at hhi
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < log L := by linarith
  have hy0 : 0 < y := by unfold y lowerScale; change 0 < (L * log L) ^ ((2:ℝ)/3); positivity
  have hlogy : log y ≤ 2 * log L := by
    change log ((L * log L) ^ ((2:ℝ)/3)) ≤ _
    rw [log_rpow (by positivity),log_mul hL0.ne' hl0.ne']
    linarith [log_le_self hl0.le]
  have scale : y * √y = L * log L := by
    change (L * log L) ^ ((2:ℝ)/3) * √((L * log L) ^ ((2:ℝ)/3)) = _
    rw [sqrt_eq_rpow,← rpow_mul (by positivity),← rpow_add (by positivity)]
    norm_num
  have hQ0 : 0 < Q := by omega
  have hmq : ((m-1:ℕ):ℝ) * log Q ≤ L := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hm)
  have hiter : ((m-1:ℕ):ℝ) * (√y * log L) ≤ y / c := by
    have hmc := (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (m-1))).trans hmq
    apply (le_div_iff₀ hc).mpr
    apply le_of_mul_le_mul_right _ hy0
    calc
      _ = ((m-1:ℕ):ℝ) * (c * y) * (√y * log L) := by ring
      _ ≤ L * (√y * log L) := mul_le_mul_of_nonneg_right hmc (by positivity)
      _ = y * y := by
        rw [show L * (√y * log L) = L * log L * √y by ring,← scale,mul_assoc,mul_self_sqrt hy0.le]
  have hcost : ((m-1:ℕ):ℝ) * (stepConstant R * √y * log y) ≤
      2 * stepConstant R / c * y := by
    calc
      _ ≤ ((m-1:ℕ):ℝ) * (stepConstant R * √y * (2 * log L)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogy (by positivity)) (by positivity)
      _ = 2 * stepConstant R * (((m-1:ℕ):ℝ) * (√y * log L)) := by ring
      _ ≤ 2 * stepConstant R * (y / c) := mul_le_mul_of_nonneg_left hiter (by positivity)
      _ = _ := by ring
  change exp (-(C + 2 * stepConstant R / c) * y) ≤ (η y R)^(m-1) / Q
  unfold η
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp,log_div (by positivity)
    (by positivity),log_pow,log_exp]
  linarith only [hcost,hhi]

end Intersective.Retained
