import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic

/-! # Squarefree denominators and separation of reduced fractions

The complement of the squarefree integers is covered by the multiples
of squares d², d ≥ 2. The bound 1/d² ≤ 1/(d−1/2) − 1/(d+1/2)
makes the estimate telescope without any asymptotic input.
-/

noncomputable section
open Finset
namespace Intersective.Shifted

def sfDenoms (Q : ℕ) : Finset ℕ := (Icc 1 Q).filter Squarefree

private def squareMultiples (Q i : ℕ) :=
  (Icc 1 (Q / ((i+2)*(i+2)))).image (fun m => m * ((i+2)*(i+2)))

private theorem bad_denoms_subset (Q : ℕ) :
    ((Icc 1 Q).filter fun q => ¬ Squarefree q) ⊆
      (range Q).biUnion (squareMultiples Q) := by
  intro q hq
  obtain ⟨hq', hn⟩ := mem_filter.mp hq
  obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq'
  rw [Nat.squarefree_iff_prime_squarefree] at hn
  push Not at hn
  obtain ⟨p, hp, hd⟩ := hn
  have hp2 := hp.two_le
  have hpQ := (Nat.le_of_dvd hq1 (dvd_trans (dvd_mul_right p p) hd)).trans hqQ
  refine mem_biUnion.mpr ⟨p - 2, mem_range.mpr (by omega), ?_⟩
  unfold squareMultiples
  rw [Nat.sub_add_cancel hp2]
  obtain ⟨m, hm⟩ := hd
  have he : m * (p*p) = q := (Nat.mul_comm _ _).trans hm.symm
  have hm1 : 1 ≤ m := by
    by_contra! h
    rw [show m = 0 by omega, zero_mul] at he
    omega
  exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm1,
    (Nat.le_div_iff_mul_le (by positivity)).mpr (he.trans_le hqQ)⟩, he⟩

private theorem multiple_bound (Q i : ℕ) :
    ((squareMultiples Q i).card : ℝ) ≤
      (Q:ℝ) / ((i:ℝ) + 3/2) - (Q:ℝ) / (((i+1 : ℕ) : ℝ) + 3/2) := by
  have hc : (squareMultiples Q i).card ≤ Q / ((i+2)*(i+2)) := by
    unfold squareMultiples
    exact card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  have hm : (squareMultiples Q i).card * ((i+2)*(i+2)) ≤ Q :=
    (Nat.le_div_iff_mul_le (by positivity)).mp hc
  have hmr : ((squareMultiples Q i).card : ℝ) * (((i:ℝ)+2)*(i+2)) ≤ Q := by
    exact_mod_cast hm
  calc
    _ ≤ (Q:ℝ) / (((i:ℝ)+2)*(i+2)) := (le_div_iff₀ (by positivity)).mpr hmr
    _ ≤ _ := by
      push_cast
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) Q]

theorem sfDenoms_card (Q : ℕ) : (Q:ℝ) / 4 ≤ (sfDenoms Q).card := by
  let bad := (Icc 1 Q).filter fun q => ¬ Squarefree q
  have hbad : bad.card ≤ ∑ i ∈ range Q, (squareMultiples Q i).card :=
    (card_le_card (bad_denoms_subset Q)).trans card_biUnion_le
  have hb : (bad.card:ℝ) ≤ (Q:ℝ) / (0 + 3/2) - (Q:ℝ) / ((Q:ℝ) + 3/2) := by
    calc
      _ ≤ ∑ i ∈ range Q, ((squareMultiples Q i).card:ℝ) := by exact_mod_cast hbad
      _ ≤ ∑ i ∈ range Q, ((Q:ℝ) / ((i:ℝ) + 3/2) -
            (Q:ℝ) / (((i+1:ℕ):ℝ) + 3/2)) := sum_le_sum fun i _ => multiple_bound Q i
      _ = _ := by
        simpa only [Nat.cast_zero] using
          sum_range_sub' (fun i : ℕ => (Q:ℝ) / ((i:ℝ) + 3/2)) Q
  have hc : (sfDenoms Q).card + bad.card = Q := by
    unfold sfDenoms bad
    rw [card_filter_add_card_filter_not, Nat.card_Icc]
    omega
  have hcr : ((sfDenoms Q).card : ℝ) + bad.card = Q := by exact_mod_cast hc
  have hr : 0 ≤ (Q:ℝ) / ((Q:ℝ) + 3/2) := by positivity
  rw [zero_add, div_div_eq_mul_div] at hb
  linarith [Nat.cast_nonneg (α := ℝ) Q]

/-- Reduced fractions in [0,1) with squarefree denominators no larger than Q.
Pairs are ordered as (denominator, numerator). -/
def farey (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((sfDenoms Q) ×ˢ range Q).filter fun i => i.2 < i.1 ∧ i.1.Coprime i.2

def frac (i : ℕ × ℕ) : ℝ := (i.2:ℝ) / i.1

theorem sum_farey (Q : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ i ∈ farey Q, f i =
      ∑ q ∈ sfDenoms Q, ∑ a ∈ range q with q.Coprime a, f (q,a) := by
  rw [farey, sum_filter, sum_product]
  refine sum_congr rfl fun q hq => ?_
  have hle := (mem_Icc.mp (mem_filter.mp hq).1).2
  change (∑ a ∈ range Q, if a < q ∧ q.Coprime a then f (q,a) else 0) = _
  rw [← sum_filter]
  have he : ((range Q).filter fun a => a < q ∧ q.Coprime a) =
      (range q).filter (fun a => q.Coprime a) := by
    ext a
    simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.1.trans_le hle, h⟩⟩
  rw [he]

private theorem numerator_ne {a b q r : ℕ} (ha : a < q) (hb : b < r)
    (hqa : q.Coprime a) (hrb : r.Coprime b) (hne : (q,a) ≠ (r,b)) (k : ℤ) :
    (a:ℤ)*r - (b:ℤ)*q - k*((q:ℤ)*r) ≠ 0 := by
  intro he
  have hq : (0:ℤ) < q := by exact_mod_cast (Nat.zero_lt_of_lt ha)
  have hr : (0:ℤ) < r := by exact_mod_cast (Nat.zero_lt_of_lt hb)
  have hp : 0 < (q:ℤ)*r := by positivity
  have hu : (a:ℤ)*r < (q:ℤ)*r := mul_lt_mul_of_pos_right (by exact_mod_cast ha) hr
  have hv : (b:ℤ)*q < (q:ℤ)*r := by
    rw [mul_comm (q:ℤ)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hb) hq
  have hx : 0 ≤ (a:ℤ)*r := by positivity
  have hy : 0 ≤ (b:ℤ)*q := by positivity
  have hk : k = 0 := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · have hh := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) hp.le
      linarith only [he, hv, hx, hh]
    · have hh := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) hp.le
      linarith only [he, hu, hy, hh]
  rw [hk, zero_mul, sub_zero, sub_eq_zero] at he
  have hnat : a*r = b*q := by exact_mod_cast he
  have hd : q ∣ r := hqa.dvd_of_dvd_mul_left (hnat.symm ▸ dvd_mul_left q b)
  have hd' : r ∣ q := hrb.dvd_of_dvd_mul_left (hnat ▸ dvd_mul_left r a)
  have eq := Nat.dvd_antisymm hd hd'
  subst r
  have hab := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt ha) hnat
  exact hne (by rw [hab])

/-- Cross-multiplication proves separation also across the cut of the circle. -/
theorem farey_sep {Q N : ℕ} (h : Q*Q ≤ N) {i j : ℕ × ℕ}
    (hi : i ∈ farey Q) (hj : j ∈ farey Q) (hne : i ≠ j) (k : ℤ) :
    (1:ℝ)/N ≤ |frac i - frac j - k| := by
  rcases i with ⟨q,a⟩
  rcases j with ⟨r,b⟩
  obtain ⟨h₁, ha, hqa⟩ := mem_filter.mp hi
  obtain ⟨h₂, hb, hrb⟩ := mem_filter.mp hj
  obtain ⟨hq, hqQ⟩ := mem_Icc.mp (mem_filter.mp (mem_product.mp h₁).1).1
  obtain ⟨hr, hrQ⟩ := mem_Icc.mp (mem_filter.mp (mem_product.mp h₂).1).1
  have hqr : q*r ≤ N := (Nat.mul_le_mul hqQ hrQ).trans h
  have hq' : (0:ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt ha)
  have hr' : (0:ℝ) < r := by exact_mod_cast (Nat.zero_lt_of_lt hb)
  have hl : (1:ℝ) ≤ |(a:ℝ)*r - (b:ℝ)*q - k*((q:ℝ)*r)| := by
    exact_mod_cast Int.one_le_abs (numerator_ne ha hb hqa hrb hne k)
  change (1:ℝ)/N ≤ |(a:ℝ)/q - (b:ℝ)/r - k|
  have he : (a:ℝ)/q - (b:ℝ)/r - k =
      ((a:ℝ)*r - (b:ℝ)*q - k*((q:ℝ)*r)) / ((q:ℝ)*r) := by
    field_simp
  rw [he, abs_div, abs_of_pos (mul_pos hq' hr')]
  exact (one_div_le_one_div_of_le (mul_pos hq' hr') (by exact_mod_cast hqr)).trans
    (div_le_div_of_nonneg_right hl (mul_pos hq' hr').le)

end Intersective.Shifted
