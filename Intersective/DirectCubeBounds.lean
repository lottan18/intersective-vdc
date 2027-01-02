import Intersective.DirectCubeStep
import Intersective.LocalSymmetry

/-!
# Section 3. Bounds for the cubic sums before stabilization

At the last nonconstant index n, write m = 3n + r. The case r = 1 uses
the monomial estimate. For r = 2 or 3 the previous descent suffices,
with the trivial bound at the exceptional prime 3. We keep both the sharp
estimate needed for positivity and the degree-three bound used to truncate
the product in Section 4.
-/
noncomputable section
open Polynomial Finset Real
namespace Intersective.DirectCube
variable {p : ℕ} [hp : Fact p.Prime] {a m n j : ℕ}

theorem descend (ha : IsUnit (a : ℤ_[p])) (hm : 3*n < m) (hj : j ≤ n) :
    (p:ℝ)^(n-j) * ‖S p a m j‖ = ‖S p a m n‖ := by
  induction n, hj using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [step ha (by omega) (by omega), norm_mul, Complex.norm_natCast,
      show i+1-j = i-j+1 by omega, pow_succ',mul_assoc,ih (by omega)]

private theorem first (ha : IsUnit (a : ℤ_[p])) :
    ‖S p a 1 0‖ ≤ 2 * √(p:ℝ) := by
  have hn : (a:ZMod p) ≠ 0 := by
    rw [← map_natCast (PadicInt.toZMod (p := p)), residue_ne_zero_iff_unit]
    exact ha
  let f (q : ℕ) [NeZero q] := ∑ t : ZMod q, ZMod.stdAddChar ((a:ZMod q) * t^3)
  have he : S p a 1 0 = f (p^1) := by simp only [sum_formula,pow_zero,one_mul,f]
  have hv : ∀ q : ℕ, ∀ [NeZero q], q = p → f q = f p := by
    rintro _ _ rfl
    rfl
  rw [he,hv _ (pow_one p)]
  simpa [f,show (3:ℝ)-1 = 2 by norm_num] using
    (Paired.monomial_weil hn (d:=3) (by decide))

private theorem other (ha : IsUnit (a : ℤ_[p])) (hm : 3*n+1 < m) (hu : m ≤ 3*n+3) :
    (p:ℝ) * ‖S p a m n‖ ≤ 2 * √(p:ℝ) * (p:ℝ)^m ∧
      (p:ℝ) * ‖S p a m n‖ ≤ 3 * (p:ℝ)^m := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  by_cases h3 : p = 3
  · have he : (p:ℝ) = 3 := by exact_mod_cast h3
    have hle := mul_le_mul_of_nonneg_left (trivial_bound (p:=p) a m n) (Nat.cast_nonneg p : (0:ℝ) ≤ p)
    refine ⟨hle.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)), ?_⟩
    · nlinarith [Real.sq_sqrt (Nat.cast_nonneg p),Real.sqrt_nonneg (p:ℝ)]
    · rwa [← he]
  · have he := congrArg norm (step ha hm (fun h => (h3 h).elim))
    rw [stable (by omega),norm_mul,norm_pow,Complex.norm_natCast] at he
    rw [← he]
    have hsq : 1 ≤ √(p:ℝ) := by simpa using Real.sqrt_le_sqrt hp1
    exact ⟨le_mul_of_one_le_left (by positivity) (by linarith),
      le_mul_of_one_le_left (by positivity) (by norm_num)⟩

/-- The last term before stabilization has the prime modulus saving. -/
theorem last_bound (ha : IsUnit (a : ℤ_[p])) (hm : 3*n < m) (hu : m ≤ 3*n+3) :
    ‖S p a m n‖ ≤ (2 / √(p:ℝ)) * (p:ℝ)^m := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  apply le_of_mul_le_mul_left _ hp0
  have he : (p:ℝ)*(2 / √(p:ℝ) * (p:ℝ)^m) = 2 * √(p:ℝ) * (p:ℝ)^m := by
    field_simp
    rw [Real.sq_sqrt hp0.le]
  rw [he]
  rcases eq_or_lt_of_le (show 3*n+1 ≤ m by omega) with h|h
  · have ht : S p a m n = (p:ℂ)^(3*n) * S p a 1 0 := by
      simpa only [show m-3*n = 1 by omega,add_zero] using (extract (a:=a) (p:=p) hm.le 0)
    rw [ht,norm_mul,norm_pow,Complex.norm_natCast, ← h,pow_succ]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (first ha)
      (by positivity)) hp0.le).trans_eq (by ring)
  · exact (other ha h hu).1

private theorem last_degree (ha : IsUnit (a : ℤ_[p])) (hm : 3*n < m) (hu : m ≤ 3*n+3) :
    ‖S p a m n‖ ≤ 3 * (p:ℝ)^((m:ℝ) * (2/3) + n) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  rcases eq_or_lt_of_le (show 3*n+1 ≤ m by omega) with h|h
  · have ht : S p a m n = (p:ℂ)^(3*n) * S p a 1 0 := by
      simpa only [show m-3*n = 1 by omega,add_zero] using (extract (a:=a) (p:=p) hm.le 0)
    rw [ht,norm_mul,norm_pow,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (first ha) (by positivity)).trans ?_
    rw [mul_left_comm,Real.sqrt_eq_rpow,← Real.rpow_natCast, ← Real.rpow_add hp0]
    refine mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hp1 ?_)
      (by positivity) (by norm_num)
    rw [← h]
    push_cast
    linarith
  · apply le_of_mul_le_mul_left _ hp0
    refine (other ha h hu).2.trans ?_
    rw [mul_left_comm (p:ℝ),← Real.rpow_natCast,mul_comm (p:ℝ),← Real.rpow_add_one hp0.ne']
    have hle : (m:ℝ) ≤ 3*n+3 := by exact_mod_cast hu
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))
      (by norm_num)

/-- Use the exact content p^(3j) in the local bound of Section 5. -/
theorem control (ha : IsUnit (a : ℤ_[p])) (hm : 3*n < m) (hu : m ≤ 3*n+3) :
    QuasiLocal 3 3 p m (n+1) (S p a m) := by
  refine ⟨by norm_num, by norm_num, hp.out, ?_, fun i hi => stable (by omega)⟩
  refine ⟨fun j => 3*j, by intro j hj; dsimp; omega, by intro j hj; dsimp; omega, ?_⟩
  intro j hj
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  apply le_of_mul_le_mul_left _ (pow_pos hp0 (n-j))
  rw [descend ha hm (by omega)]
  refine (last_degree ha hm hu).trans_eq ?_
  rw [← Real.rpow_natCast (p:ℝ) (n-j),← Real.rpow_natCast (p:ℝ) (3*j),
    mul_assoc (3:ℝ), mul_left_comm ((p:ℝ)^((↑(n-j:ℕ)):ℝ)) (3:ℝ),
    ← Real.rpow_add hp0, ← Real.rpow_add hp0, Nat.cast_sub (show j ≤ n by omega)]
  push_cast
  congr 2
  ring

end Intersective.DirectCube
