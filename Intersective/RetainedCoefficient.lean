import Intersective.RetainedLimit

/-! # The coefficients bᵣ of the grouped sum

Each cosine contributes half its coefficient at each sign. Twisting the
walk by the cosine at Q^d r and passing to the limit selects exactly the
class Q^d r modulo Q^(d+1). This gives the bound |bᵣ| ≤ b₀ directly.
-/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace Intersective.Retained

variable {Q : ℕ} [NeZero Q]

def pairCoeff (m r : ZMod Q) : ℝ :=
  ((if m = r then 1 else 0) + (if -m = r then 1 else 0)) / 2

def b (S : Finset ℕ) (Q : ℕ) (d : ℕ) (a : ℕ → ℝ) (a₀ : ℝ) (r : ZMod Q) :=
  (if r = 0 then a₀ else 0) + ∑ n ∈ support S Q d, a n * pairCoeff (n / Q^d : ℕ) r

omit [NeZero Q] in
theorem b_zero (S : Finset ℕ) (d : ℕ) (a : ℕ → ℝ) (a₀ : ℝ) :
    b S Q d a a₀ 0 = retained S Q (d+1) a a₀ 0 := by
  have he : support S Q (d+1) = (support S Q d).filter (fun n => Q^(d+1) ∣ n) := by
    ext n
    simp only [mem_support,mem_filter]
    exact ⟨fun ⟨h,g⟩ => ⟨⟨h,(pow_dvd_pow Q (Nat.le_succ _)).trans g⟩,g⟩,
      fun ⟨⟨h,_⟩,g⟩ => ⟨h,g⟩⟩
  rw [b,ite_eq_left rfl,expand,he,sum_filter]
  refine congrArg (a₀ + ·) (sum_congr rfl fun n hn => ?_)
  simp only [tone_zero,mul_one,pairCoeff,neg_eq_zero,digit_zero (mem_support.mp hn).2]
  split <;> ring

private def gap (m k : ℕ) := if m ≤ k then k - m else m - k

private theorem gap_zero (m : ℕ) (r : ZMod Q) :
    ((gap m r.val : ℕ) : ZMod Q) = 0 ↔ (m : ZMod Q) = r := by
  unfold gap
  split
  · next h => rw [Nat.cast_sub h,ZMod.natCast_zmod_val,sub_eq_zero,eq_comm]
  · next h => rw [Nat.cast_sub (le_of_not_ge h),ZMod.natCast_zmod_val,sub_eq_zero]

private theorem tone_product (L m k : ℕ) (x : ℝ) :
    tone (L*m) x * tone (L*k) x =
      (1/2:ℝ) * (tone (L * gap m k) x + tone (L * (m+k)) x) := by
  have he : tone (L * gap m k) x =
      cos (2 * π * ((L*m:ℕ):ℝ) * x - 2 * π * ((L*k:ℕ):ℝ) * x) := by
    unfold tone gap
    split
    · next h =>
      rw [← cos_neg (_ - _),Nat.cast_mul,Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul]
      congr 1
      ring
    · next h =>
      rw [Nat.cast_mul,Nat.cast_sub (le_of_not_ge h),Nat.cast_mul,Nat.cast_mul]
      congr 1
      ring
  rw [he,show tone (L * (m+k)) x =
      cos (2 * π * ((L*m:ℕ):ℝ) * x + 2 * π * ((L*k:ℕ):ℝ) * x) by
        simp only [tone,Nat.cast_mul,Nat.cast_add]; congr 1; ring,
    ← two_mul_cos_mul_cos]
  unfold tone
  ring

section Walk
variable {P : Finset ℕ} [∀ i : ↥P, Fact i.val.Prime] (hQ : Q = ∏ p ∈ P, p)

include hQ in
private theorem limit_tone (d m : ℕ) :
    Tendsto (fun s : ℝ => average P d s (tone (Q^d * m))) atTop
      (𝓝 (if (m:ZMod Q) = 0 then 1 else 0)) := by
  have hp (p : ℕ) (hm : p ∈ P) : p.Prime := (Fact.out : (⟨p,hm⟩ : ↥P).val.Prime)
  have hd : Q^d ∣ Q^d * m := dvd_mul_right _ _
  simp only [average_tone hQ hd,ZMod.natCast_eq_zero_iff]
  have ht := decay_limit hp hQ hd
  simp only [pow_succ,Nat.mul_dvd_mul_iff_left (pow_pos (NeZero.pos Q) _)] at ht
  exact ht

include hQ in
private theorem limit_pair {n d : ℕ} (hd : Q^d ∣ n) (r : ZMod Q) :
    Tendsto (fun s : ℝ => average P d s (fun x => tone n x * tone (Q^d*r.val) x)) atTop
      (𝓝 (pairCoeff (n / Q^d : ℕ) r)) := by
  obtain ⟨m,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left m (pow_pos (NeZero.pos Q) _)]
  simp only [tone_product,average_mul,average_add]
  have ht := ((limit_tone hQ d (gap m r.val)).add (limit_tone hQ d (m+r.val))).const_mul
    (1/2:ℝ)
  simp only [gap_zero,Nat.cast_add,ZMod.natCast_zmod_val,add_eq_zero_iff_neg_eq] at ht
  simpa only [pairCoeff,div_eq_mul_inv,one_mul,mul_comm (2:ℝ)⁻¹] using ht

include hQ in
theorem limit_b (S : Finset ℕ) (d : ℕ) (a : ℕ → ℝ) (a₀ : ℝ) (r : ZMod Q) :
    Tendsto (fun s : ℝ => average P d s (fun x => retained S Q d a a₀ x * tone (Q^d*r.val) x))
      atTop (𝓝 (b S Q d a a₀ r)) := by
  simp only [expand,add_mul,sum_mul,mul_assoc,average_add,average_sum,average_mul,b]
  refine Tendsto.add ?_ (tendsto_finsetSum _ fun n hn =>
    (limit_pair hQ (mem_support.mp hn).2 r).const_mul (a n))
  simpa only [mul_ite,mul_zero,mul_one,ZMod.natCast_zmod_val] using
    (limit_tone hQ d r.val).const_mul a₀

include hQ in
theorem b_bound {S : Finset ℕ} {d : ℕ} {a : ℕ → ℝ} {a₀ : ℝ}
    (hP : ∀ x, 0 ≤ retained S Q d a a₀ x) (r : ZMod Q) :
    |b S Q d a a₀ r| ≤ b S Q d a a₀ 0 := by
  have ht := limit_translate hQ S d a a₀ 0
  simp only [zero_add,← b_zero] at ht
  refine le_of_tendsto_of_tendsto (limit_b hQ S d a a₀ r).abs ht ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (mass_nonneg P hs x),abs_of_nonneg (hP _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (hP _) (abs_cos_le_one _)) (mass_nonneg P hs x)

end Walk
end Intersective.Retained
