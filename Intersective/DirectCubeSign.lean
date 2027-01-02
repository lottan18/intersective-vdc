import Intersective.DirectCubeBounds

/-!
# Section 3. Nonnegativity of the local average at σ = 1/6

Let x = p^(1/6). The last nonconstant term in the summation by parts,
relative to the positive main term, is at most 2(x-1)/√p in absolute
value. Every preceding term is smaller by a factor x/p. The inequality
2(x-1)/√p ≤ 1-x/p controls the entire geometric sum.
-/
noncomputable section
open Finset Real
namespace Intersective.DirectCube
variable {p : ℕ} [hp : Fact p.Prime] {a m n : ℕ}

/-- The numerical inequality specific to the chosen exponent. -/
private theorem sixth {P : ℝ} (hP : 1 ≤ P) :
    let x := P^(1/6:ℝ)
    (x - 1) * (2 / √P) ≤ 1 - x / P := by
  intro x
  have hP0 : 0 < P := by linarith
  have hx : 1 ≤ x := Real.one_le_rpow hP (by norm_num)
  have h3 : x^3 = √P := by
    unfold x
    rw [← Real.rpow_mul_natCast hP0.le, Real.sqrt_eq_rpow]
    norm_num
  have hlo : 2 * (x-1) ≤ √P - 1 := by
    rw [← h3]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x^2 + x - 1 by nlinarith)]
  have hle : x ≤ √P := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
  calc
    _ = 2 * (x-1) / √P := by ring
    _ ≤ (√P-1) / √P := div_le_div_of_nonneg_right hlo (by positivity)
    _ = 1 - √P / P := by
      have he : P = √P * √P := (Real.mul_self_sqrt hP0.le).symm
      field_simp
      nlinarith
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right hle hP0.le) _

/-- The j-th summand relative to the positive main term, after the
application of the triangle inequality. -/
private theorem term (ha : IsUnit (a : ℤ_[p])) (hm : 3*n < m) (hu : m ≤ 3*n+3)
    {j : ℕ} (hj : j ≤ n) :
    let x := (p:ℝ)^(1/6:ℝ)
    ((1-x⁻¹)/(p:ℝ)^m) * ((p:ℝ)^(((↑(n+1:ℕ):ℝ)-j)*(1/6)) * ‖S p a m j‖) ≤
      (1-x/p) * (x/p)^(n-j) := by
  intro x
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hx : 1 ≤ x := Real.one_le_rpow hp1 (by norm_num)
  have hx0 : 0 < x := by linarith
  have he : (p:ℝ)^(((↑(n+1:ℕ):ℝ)-j)*(1/6)) = x * x^(n-j) := by
    unfold x
    rw [← Real.rpow_mul_natCast hp0.le,← Real.rpow_add hp0, Nat.cast_sub hj]
    push_cast
    congr 1
    ring
  rw [he]
  calc
    _ = (x - 1) * (‖S p a m n‖ / (p:ℝ)^m) * (x/p)^(n-j) := by
      rw [← descend ha hm hj,div_pow]
      field_simp
    _ ≤ (x - 1) * (2 / √(p:ℝ)) * (x/p)^(n-j) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (by positivity)).mpr (last_bound ha hm hu)) (sub_nonneg.mpr hx)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (sixth hp1) (by positivity)

theorem relative (ha : IsUnit (a : ℤ_[p])) (hm : 3*n < m) (hu : m ≤ 3*n+3) :
    ‖quasiStar p (n+1) (S p a m) (1/6) /
      (((p:ℝ)^((m:ℝ) - (1/6) * (↑(n+1:ℕ):ℝ)) : ℝ) : ℂ) - 1‖ ≤ 1 := by
  let x := (p:ℝ)^(1/6:ℝ)
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hx : 1 ≤ x := Real.one_le_rpow hp1 (by norm_num)
  have hx0 : 0 < x := by linarith
  have hd : 0 ≤ (1-x⁻¹)/(p:ℝ)^m :=
    div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx)) (by positivity)
  rw [(control ha hm hu).star_relative, Real.rpow_neg (Nat.cast_nonneg p),norm_mul,
    Complex.norm_of_nonneg hd]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hd).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range (n+1), (1-x/p) * (x/p)^(n-j) := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul,Complex.norm_of_nonneg (by positivity)]
      exact term ha hm hu (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = 1 - (x/p)^(n+1) := by
      rw [← mul_sum,mul_comm]
      have he := sum_range_reflect (fun j => (x/p)^j) (n+1)
      rw [Nat.add_sub_cancel] at he
      rw [he,geom_sum_mul_neg]
    _ ≤ 1 := sub_le_self _ (by positivity)

theorem sign (ha : IsUnit (a : ℤ_[p])) (hm : 3*n < m) (hu : m ≤ 3*n+3) :
    (quasiStar p (n+1) (S p a m) (1/6)).im = 0 ∧
    0 ≤ (quasiStar p (n+1) (S p a m) (1/6)).re := by
  constructor
  · rw [(control ha hm hu).star]
    simp [Complex.mul_im,Complex.im_sum, real]
  · have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (relative ha hm hu))).1
    rw [Complex.sub_re, Complex.div_ofReal_re,Complex.one_re] at h
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
    have hh : 0 ≤ (quasiStar p (n+1) (S p a m) (1/6)).re /
        ((p:ℝ)^((m:ℝ) - (1/6) * (↑(n+1:ℕ):ℝ))) := by linarith
    simpa using (le_div_iff₀ (by positivity)).mp hh

end Intersective.DirectCube
