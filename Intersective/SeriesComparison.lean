import Intersective.Power

/-!
# Arithmetic of the exponent comparison in the introduction

We assume exactly the parameter restrictions quoted in the footnote
from the cited OpenAI bound. Only the comparison of the exponents is proved here.
-/
noncomputable section
namespace Intersective.Comparison

variable {k L t : ℕ} {a₀ : ℝ}

def δ (k : ℕ) : ℝ := 1 / (100 * (k:ℝ) * 2^k)

def ζ (k : ℕ) : ℝ := 1 / (2000 * (k:ℝ)^2)

def tSet (k : ℕ) : Set ℕ := {j | 0 < j ∧ 5 < (j + 1:ℝ) * δ k / 2}

def d (L t : ℕ) : ℕ := L.factorial^(2*t+1)

/-- The upper bound for cₖ in the display in the introduction. -/
def bound (k : ℕ) : ℝ :=
  1 / ((2*(k:ℝ) + 8000*(k:ℝ)^2) *
    ((50*k*2^k+1).factorial:ℝ)^(2000*k*2^k+1))

lemma length_bound (hk : 0 < k) (hL : 2 < 4 * δ k * L) :
    50*k*2^k+1 ≤ L := by
  have hr : 0 < (k:ℝ) := by positivity
  have h : (50:ℝ) * k * 2^k < L := by
    unfold δ at hL
    field_simp at hL
    linarith only [hL]
  exact Nat.succ_le_of_lt (by exact_mod_cast h)

lemma t_condition (hk : 0 < k) :
    5 < (t+1:ℝ) * δ k / 2 ↔ 1000*k*2^k ≤ t := by
  have hr : 0 < (k:ℝ) := by positivity
  have he : 5 < (t+1:ℝ) * δ k / 2 ↔ (1000:ℝ)*k*2^k < t+1 := by
    unfold δ
    field_simp
    constructor <;> intro h <;> linarith only [h]
  rw [he,← Nat.lt_succ_iff]
  norm_cast

lemma least_t (hk : 0 < k) : IsLeast (tSet k) (1000*k*2^k) :=
  ⟨⟨by positivity,(t_condition hk).mpr le_rfl⟩, fun _ ht => (t_condition hk).mp ht.2⟩

lemma d_bound (hk : 0 < k) (hL : 2 < 4 * δ k * L)
    (ht : IsLeast (tSet k) t) :
    (50*k*2^k+1).factorial^(2000*k*2^k+1) ≤ d L t := by
  rw [d,ht.unique (least_t hk),show 2*(1000*k*2^k) = 2000*k*2^k by ring]
  exact Nat.pow_le_pow_left (Nat.factorial_le (length_bound hk hL)) _

lemma denominator : 2*((k:ℝ) + 2/ζ k) = 2*(k:ℝ) + 8000*(k:ℝ)^2 := by
  rw [ζ,one_div,div_inv_eq_mul]
  ring

theorem exponent_le_bound (hk : 0 < k) (hL : 2 < 4 * δ k * L)
    (ht : IsLeast (tSet k) t) (ha : a₀ ≤ (2*((k:ℝ) + 2/ζ k))⁻¹) :
    a₀ / d L t ≤ bound k := by
  have hd : ((50*k*2^k+1).factorial:ℝ)^(2000*k*2^k+1) ≤ d L t := by
    exact_mod_cast d_bound hk hL ht
  have hp : 0 < ((50*k*2^k+1).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [denominator,← one_div] at ha
  refine (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ (d L t : ℝ))).trans ?_
  rw [bound,div_div]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hd (by positivity))

lemma factorial_ge_square (hk : 0 < k) : k^2 ≤ (50*k*2^k+1).factorial := by
  have he : k ≤ 50*k*2^k :=
    le_trans (by omega : k ≤ 50*k) (Nat.le_mul_of_pos_right _ (by positivity))
  apply le_trans _ (Nat.factorial_le (Nat.succ_le_succ he))
  rw [Nat.factorial_succ,pow_two]
  exact Nat.mul_le_mul (Nat.le_succ k) (Nat.self_le_factorial k)

theorem bound_lt_strong (hk : 0 < k) : bound k < strongExponent k := by
  have h : (k:ℝ)^2 ≤ ((50*k*2^k+1).factorial:ℝ)^(2000*k*2^k+1) := by
    exact_mod_cast (factorial_ge_square hk).trans (Nat.le_pow (Nat.succ_pos _))
  rw [bound,strongExponent]
  apply one_div_lt_one_div_of_lt (by positivity)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [show 32 * (k:ℝ)^4 = 32 * (k:ℝ)^2 * (k:ℝ)^2 by ring]
  exact mul_lt_mul_of_pos_right
    (by linarith [show 0 < (k:ℝ)^2 by positivity,show 0 < (k:ℝ) by positivity]) (by positivity)

theorem comparison (hk : 2 ≤ k) (hL : 2 < 4 * δ k * L)
    (ht : IsLeast (tSet k) t) (ha : a₀ ≤ (2*((k:ℝ) + 2/ζ k))⁻¹) :
    a₀ / d L t ≤ bound k ∧ bound k < strongExponent k :=
  ⟨exponent_le_bound (by omega) hL ht ha,bound_lt_strong (by omega)⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4000

/-- Check a 3126-digit lower bound once. The much larger power below
is compared by monotonicity, without expanding it. -/
lemma factorial_1201_nat : 10^3125 < Nat.factorial 1201 := by decide +kernel

private lemma cast_pow_lt {n r : ℕ} (hr : 10^n < r) : (10:ℝ)^n < (r:ℝ) := by
  exact_mod_cast hr

/-- One over ten to the indicated power. Keeping the exponent symbolic
avoids evaluating an integer with 150 million digits. -/
@[irreducible] def inverseTenPow (n : ℕ) : ℝ := 1 / (10:ℝ)^n

private lemma denominator_comparison {m n r s : ℕ} {z : ℝ}
    (h : 10^r < Nat.factorial m) (hn : n < r*s) (hz : 1 ≤ z) :
    1 / (z * (Nat.factorial m:ℝ)^s) < inverseTenPow n := by
  have hd : (10:ℝ)^n < (Nat.factorial m:ℝ)^s := by
    calc
      _ < (10:ℝ)^(r*s) := pow_lt_pow_right₀ (by norm_num) hn
      _ = ((10:ℝ)^r)^s := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (by norm_num) _) (cast_pow_lt h).le _
  have hp : 0 < (10:ℝ)^n := pow_pos (by norm_num) _
  unfold inverseTenPow
  exact one_div_lt_one_div_of_lt hp (hd.trans_le (le_mul_of_one_le_left (hp.trans hd).le hz))

structure Below (k n : ℕ) : Prop where
  lt : bound k < inverseTenPow n

private lemma bound_general {n r : ℕ}
    (hf : 10^r < (50*k*2^k + 1).factorial) (hn : n < r * (2000*k*2^k+1))
    (hz : 1 ≤ 2*(k:ℝ)+8000*(k:ℝ)^2) : Below k n :=
  ⟨denominator_comparison hf hn hz⟩

theorem cubic_bound : Below 3 150000000 := by
  exact bound_general (k:=3) (n:=150000000) (r:=3125)
    factorial_1201_nat (by decide) (by norm_num)

structure ParameterBound (a₀ : ℝ) (L t n : ℕ) : Prop where
  lt : a₀ / d L t < inverseTenPow n

private lemma comparison_general {n : ℕ} (hk : 0 < k) (hc : Below k n)
    (hL : 2 < 4 * δ k * L)
    (ht : IsLeast (tSet k) t) (ha : a₀ ≤ (2*((k:ℝ) + 2/ζ k))⁻¹) :
    ParameterBound a₀ L t n :=
  ⟨(exponent_le_bound hk hL ht ha).trans_lt hc.lt⟩

theorem cubic_comparison (hL : 2 < 4 * δ 3 * L)
    (ht : IsLeast (tSet 3) t) (ha : a₀ ≤ (2*((3:ℝ) + 2/ζ 3))⁻¹) :
    ParameterBound a₀ L t 150000000 ∧ strongExponent 3 = 1 / 2592 := by
  refine ⟨?_,by norm_num [strongExponent]⟩
  exact comparison_general (k:=3) (n:=150000000) (by decide) cubic_bound hL ht ha

end Intersective.Comparison
