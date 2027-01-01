import Intersective.Witness

/-! # A progression of multiples

The Fejér kernel of order K = ⌊N/d⌋ + 1 at dθ, normalized to take
the value one at zero, gives a witness of constant term 1/K.
-/
noncomputable section
open Finset Real
namespace Intersective
namespace Fejer

def pairs (K : ℕ) := range K ×ˢ range K

def frequency (d : ℕ) (i : ℕ × ℕ) := d * ((i.1:ℤ) - i.2).natAbs

def kernel (K d : ℕ) (θ : ℝ) :=
  ∑ i ∈ pairs K, cos (2 * π * (frequency d i:ℝ) * θ)

theorem kernel_zero (K d : ℕ) : kernel K d 0 = (K:ℝ)^2 := by
  simp [kernel,pairs,sq]

theorem kernel_nonneg (K d : ℕ) (θ : ℝ) : 0 ≤ kernel K d θ := by
  let φ (i : ℕ) := 2 * π * (d:ℝ) * i * θ
  have hdiff (i j : ℕ) :
      cos (2 * π * (frequency d (i,j):ℝ) * θ) = cos (φ i - φ j) := by
    have h : (((i:ℤ)-j).natAbs:ℝ) = |(i:ℝ)-j| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,
        Int.cast_natCast,Int.cast_natCast]
    simp only [frequency,Nat.cast_mul,h,φ]
    rcases le_total (j:ℝ) i with hji | hij
    · rw [abs_of_nonneg (sub_nonneg.mpr hji)]
      congr 1
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hij),← cos_neg (_ - _)]
      congr 1
      ring
  have hid : kernel K d θ =
      (∑ i ∈ range K, cos (φ i))^2 + (∑ i ∈ range K, sin (φ i))^2 := by
    rw [kernel,pairs,sum_product]
    simp only [hdiff,cos_sub,sum_add_distrib,← mul_sum,← sum_mul,sq]
  rw [hid]
  positivity

/-- The K diagonal pairs are exactly the constant term in the sum. -/
theorem split_diagonal (K d : ℕ) (θ : ℝ) :
    kernel K d θ = K +
      ∑ i ∈ pairs K with i.1 ≠ i.2, cos (2 * π * (frequency d i:ℝ) * θ) := by
  rw [kernel,← sum_filter_add_sum_filter_not (pairs K) (fun i => i.1 = i.2)]
  congr 1
  rw [sum_filter,pairs,sum_product]
  have he (i : ℕ) (hi : i ∈ range K) :
      (∑ j ∈ range K, if i = j then cos (2 * π * (frequency d (i,j):ℝ) * θ) else 0) = 1 := by
    simp [hi,frequency]
  rw [sum_congr rfl he]
  simp

theorem progression_bound {F : Set ℤ} {N d : ℕ} (hd : 0 < d)
    (hF : ∀ m : ℕ, 0 < m → ((d*m:ℕ):ℤ) ∈ F ∨ -((d*m:ℕ):ℤ) ∈ F) :
    delta F N ≤ 1 / ((N / d + 1 : ℕ) : ℝ) := by
  let K := N / d + 1
  have hK : 0 < K := Nat.succ_pos _
  let S := (pairs K).filter (fun i => i.1 ≠ i.2)
  have hf (i : ℕ × ℕ) (hi : i ∈ S) : frequency d i ∈ freqs F N := by
    obtain ⟨hi,hne⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_product.mp hi
    have h1' := mem_range.mp h1
    have h2' := mem_range.mp h2
    have hp : 0 < ((i.1:ℤ)-i.2).natAbs := by omega
    have hu : ((i.1:ℤ)-i.2).natAbs ≤ N / d := by unfold K at h1' h2'; omega
    exact mem_freqs.mpr ⟨⟨Nat.mul_pos hd hp,(Nat.mul_le_mul_left d hu).trans
      (Nat.mul_div_le N d)⟩,hF _ hp⟩
  let a (m : ℕ) := ∑ _i ∈ S with frequency d _i = m, (1:ℝ) / (K:ℝ)^2
  have he (θ : ℝ) :
      cosineSum (freqs F N) id a (1 / (K:ℝ)) θ = kernel K d θ / (K:ℝ)^2 := by
    rw [cosineSum,split_diagonal,add_div,show (K:ℝ) / (K:ℝ)^2 = 1 / K by field_simp]
    refine congrArg ((1/(K:ℝ)) + ·) ?_
    rw [← sum_fiberwise_of_maps_to hf, sum_div]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_div]
    unfold a
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2,id_eq]
    ring
  refine delta_le (a := a) ⟨fun θ => ?_,?_⟩
  · rw [he]
    exact div_nonneg (kernel_nonneg K d θ) (sq_nonneg _)
  · rw [he,kernel_zero,div_self (by positivity)]

end Fejer
end Intersective
