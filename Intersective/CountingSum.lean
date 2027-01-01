import Intersective.CountingBoxes
import Mathlib.Analysis.PSeries

/-! ## Theorem 3, summation over the exact height of the repeated factor

For k ≥ 3 the count is made separately for each r from 1 through ⌊k/2⌋.
Each box includes all degrees ≤ r, giving an upper bound for degree r. For k = 2 one instead counts the integer root by its
absolute value, which corresponds to r = 0. Grouping 0 with 1 in the
first height interval includes the root 0.
-/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace Intersective.Counting

private def bucket (r t : ℕ) := if t = 1 then box r 1 else shell r t

private lemma mem_bucket {g : ℤ[X]} {r : ℕ} (hg : g.natDegree ≤ r) :
    g ∈ bucket r (max 1 (height g)) := by
  unfold bucket
  split
  next h => exact mem_box.mpr ⟨hg, heightLE_iff.mpr (by omega)⟩
  next h => exact mem_shell hg (by omega) (by omega)

private lemma card_bucket_le {r t : ℕ} (ht : 1 ≤ t) :
    (bucket r t).card ≤ 3*(r+1)*(3*t)^r := by
  unfold bucket
  split
  next h =>
    rw [h, card_box, pow_succ, mul_comm _ (2*1+1)]
    simp only [Nat.reduceAdd, mul_one]
    gcongr
    omega
  next _ => exact (card_shell_le r ht).trans (by gcongr; omega)

private def block (r l B t : ℕ) (φ : ℤ[X] × ℤ[X] → ℤ[X]) :=
  ((bucket r t) ×ˢ box l (B/t^2)).image φ

def factors (r l B : ℕ) (φ : ℤ[X] × ℤ[X] → ℤ[X]) :=
  ((Icc 1 B).filter fun t => t^2 ≤ B).biUnion fun t => block r l B t φ

theorem mem_factors {r l B : ℕ} (φ : ℤ[X] × ℤ[X] → ℤ[X]) {g u : ℤ[X]}
    (hg : g.natDegree ≤ r) (hu : u.natDegree ≤ l) (hu' : u ≠ 0)
    (h : (max 1 (height g))^2 * height u ≤ B) :
    φ (g,u) ∈ factors r l B φ := by
  let t := max 1 (height g)
  have ht : 1 ≤ t := le_max_left _ _
  have ht2 : t^2 ≤ B :=
    (Nat.le_mul_of_pos_right _ (height_pos hu')).trans h
  have htb : t ≤ B := by nlinarith
  refine mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_Icc.mpr ⟨ht, htb⟩, ht2⟩, ?_⟩
  refine mem_image.mpr ⟨(g,u), mem_product.mpr ⟨mem_bucket hg, mem_box.mpr ⟨hu, ?_⟩⟩, rfl⟩
  apply heightLE_iff.mpr
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < t^2)).mpr (by rw [mul_comm]; exact h)

/-- After multiplying by t², the size of the block is bounded independently of t.
Here l = k - 2, and r + 2 ≤ 2(l+1) is the convergence condition. -/
private lemma card_block_mul_le {r l B t : ℕ} (φ : ℤ[X] × ℤ[X] → ℤ[X])
    (hr : r + 2 ≤ 2*(l+1)) (ht : 1 ≤ t) (htB : t^2 ≤ B) :
    (block r l B t φ).card * t^2 ≤ 3*(r+1)*3^r*(3*B)^(l+1) := by
  let m := B/t^2
  have hm : (2*m+1)*t^2 ≤ 3*B := by
    have hmt : m*t^2 ≤ B := Nat.div_mul_le_self _ _
    nlinarith
  have hu : (block r l B t φ).card ≤ (bucket r t).card * (2*m+1)^(l+1) := by
    simpa only [block, card_product, card_box, m] using
      (card_image_le (f := φ) (s := bucket r t ×ˢ box l (B/t^2)))
  calc
    _ ≤ 3*(r+1)*(3*t)^r*(2*m+1)^(l+1)*t^2 :=
      Nat.mul_le_mul_right _ (hu.trans (Nat.mul_le_mul_right _ (card_bucket_le ht)))
    _ = 3*(r+1)*3^r*((2*m+1)^(l+1)*t^(r+2)) := by rw [mul_pow, pow_add]; ring
    _ ≤ 3*(r+1)*3^r*((2*m+1)^(l+1)*t^(2*(l+1))) := by gcongr
    _ = 3*(r+1)*3^r*((2*m+1)*t^2)^(l+1) := by rw [pow_mul, mul_pow]
    _ ≤ _ := by gcongr

def squareSum : ℝ := ∑' t : ℕ, 1 / (t : ℝ)^2

theorem squareSum_nonneg : 0 ≤ squareSum := tsum_nonneg fun _ => by positivity

theorem card_factors_le {r l B : ℕ} (φ : ℤ[X] × ℤ[X] → ℤ[X])
    (hr : r + 2 ≤ 2*(l+1)) :
    ((factors r l B φ).card : ℝ) ≤ 3*(r+1 : ℝ)*3^r*(3*(B : ℝ))^(l+1)*squareSum := by
  let S := (Icc 1 B).filter fun t => t^2 ≤ B
  let A : ℝ := 3*(r+1 : ℝ)*3^r*(3*(B : ℝ))^(l+1)
  have hsum : Summable (fun t : ℕ => 1 / (t : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  calc
    _ ≤ (↑(∑ t ∈ S, (block r l B t φ).card) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ = ∑ t ∈ S, ((block r l B t φ).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ t ∈ S, A * (1 / (t : ℝ)^2) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨ht', htB⟩ := mem_filter.mp ht
      have ht1 := (mem_Icc.mp ht').1
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
      unfold A
      exact_mod_cast card_block_mul_le φ hr ht1 htB
    _ = A * ∑ t ∈ S, 1 / (t : ℝ)^2 := by rw [Finset.mul_sum]
    _ ≤ A * squareSum :=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum S (fun _ _ => by positivity))
        (by unfold A; positivity)

end Intersective.Counting
