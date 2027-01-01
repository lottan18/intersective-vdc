import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Cost of a single Harnack comparison

With `y = (log N)^(2/3)`, both the number of grid depths and the
logarithm of the time ratio are bounded by constant multiples of `√y`.
The sector exponent has the same order. Their product therefore costs
only a constant multiple of `y` in the logarithm of the lower bound.
-/
noncomputable section
open Finset Filter Real
namespace Intersective.Sharp

def scale (N : ℕ) := (log (N : ℝ)) ^ ((2 : ℝ) / 3)

theorem scale_tendsto : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/3)).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

private theorem scale_identity {N : ℕ} (hN : 0 < log N) :
    scale N * √(scale N) = log N := by
  unfold scale
  rw [sqrt_eq_rpow, ← rpow_mul hN.le, ← rpow_add hN]
  norm_num

private theorem time_bound {N Q m K : ℕ} {c : ℝ}
    (hN : 0 < N) (hL : 1 ≤ log N) (hy : 1 ≤ scale N)
    (hQ : 1 < Q) (hc : 0 < c) (hlo : c * scale N ≤ log Q)
    (hm : Q^(m-1) ≤ N) (hK : 1 ≤ K) (hKy : (K:ℝ) ≤ scale N) :
    log ((K:ℝ) * ((2:ℝ)^m * log (2*(N:ℝ)))) ≤ (7 + 1/c) * √(scale N) := by
  let y := scale N
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hs : 1 ≤ √y := le_sqrt_of_sq_le (by simpa using hy)
  have he : y * √y = log N := scale_identity (zero_lt_one.trans_le hL)
  have he' : (√y)^3 = log N := by rw [pow_succ, sq_sqrt hy0.le, he]
  have htwo : log 2 ≤ 1 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h2 : log (2*(N:ℝ)) = log 2 + log N := log_mul (by norm_num) (by positivity)
  have h2pos : 0 < log (2*(N:ℝ)) := by
    rw [h2]
    linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hQ0 : 0 < Q := by omega
  have hmq : ((m-1:ℕ):ℝ) * log Q ≤ log N := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hm)
  have hmc : ((m-1:ℕ):ℝ) ≤ √y / c := by
    apply (le_div_iff₀ hc).mpr
    apply le_of_mul_le_mul_right _ hy0
    rw [mul_assoc, mul_comm (√y), he]
    exact (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (m-1))).trans hmq
  have hm' : (m:ℝ) * log 2 ≤ √y / c + √y := by
    have hm1 : (m:ℝ) ≤ ((m-1:ℕ):ℝ) + 1 := by
      exact_mod_cast (show m ≤ (m-1) + 1 by omega)
    exact (mul_le_of_le_one_right (by positivity) htwo).trans
      (hm1.trans (add_le_add hmc hs))
  have hk' : log K ≤ 2 * √y := by
    refine (log_le_log (by positivity) hKy).trans ?_
    change log y ≤ _
    calc
      _ = log ((√y)^2) := by rw [sq_sqrt hy0.le]
      _ ≤ _ := by rw [log_pow, Nat.cast_ofNat]; linarith [log_le_self (sqrt_nonneg y)]
  have hl' : log (log (2*(N:ℝ))) ≤ 4 * √y := by
    have h : log (2*(N:ℝ)) ≤ 2 * (√y)^3 := by rw [he', h2]; linarith
    refine (log_le_log h2pos h).trans ?_
    rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
    linarith [log_le_self (sqrt_nonneg y)]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) h2pos.ne', log_pow]
  change log K + ((m:ℝ) * log 2 + log (log (2*(N:ℝ)))) ≤ (7 + 1 / c) * √y
  refine (add_le_add hk' (add_le_add hm' hl')).trans_eq ?_
  ring

/-- The grid filter, the no-jump atom, the Harnack comparison and the
late-time factor of two together have logarithmic cost `O_h(scale N)`. -/
theorem total_loss (R : ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      ∀ Q m K : ℕ, 1 < Q → c * scale N ≤ log Q → log Q ≤ C * scale N →
        Q^(m-1) ≤ N → 1 ≤ K → (K:ℝ) ≤ scale N →
          exp (-B * scale N) ≤ exp (-1) / Q *
            (((1 : ℝ) / K) / ((2:ℝ)^m * log (2*(N:ℝ)))) ^
              (2 * √(1 + 4*(R:ℝ) * scale N)) / 2 := by
  let D : ℝ := 2 * √(1 + 4*(R:ℝ))
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C + 2 + D * (7 + 1/c), by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlog.eventually_ge_atTop 1,
    scale_tendsto.eventually_ge_atTop 1] with N hN hL hy
  intro Q m K hQ hlo hhi hm hK hKy
  let y := scale N
  let t := (2:ℝ)^m * log (2*(N:ℝ))
  let r := 2 * √(1 + 4*(R:ℝ) * y)
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have ht : 0 < t := by
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    exact mul_pos (by positivity) (log_pos (by linarith))
  have hQ0 : 0 < Q := by omega
  have hr : r ≤ D * √y := by
    unfold r D
    rw [mul_assoc (2 : ℝ) _ (√y), ← sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by dsimp [y]; linarith only [hy]))
      (by norm_num)
  have htime : log (K * t) ≤ (7 + 1/c) * √y :=
    time_bound hN hL hy hQ hc hlo hm hK hKy
  have hprod : log (K * t) * r ≤ D * (7 + 1/c) * y := by
    calc
      _ ≤ ((7 + 1/c) * √y) * (D * √y) :=
        mul_le_mul htime hr (by unfold r; positivity) (by positivity)
      _ = D * (7 + 1/c) * (√y * √y) := by ring
      _ = _ := by rw [mul_self_sqrt hy0.le]
  have htwo : log 2 ≤ 1 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  change exp (-(C + 2 + D * (7 + 1/c)) * y) ≤ exp (-1) / Q * ((1 / K) / t) ^ r / 2
  have hfrac : (1 / (K : ℝ)) / t = ((K : ℝ)*t)⁻¹ := by field_simp
  rw [hfrac]
  rw [← log_le_log_iff (by positivity) (by positivity), log_exp,
    log_div (by positivity) (by norm_num), log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_exp, log_rpow (by positivity), log_inv]
  change log Q ≤ C * y at hhi
  change 1 ≤ y at hy
  linarith only [hhi, hy, htwo, hprod]

end Intersective.Sharp
