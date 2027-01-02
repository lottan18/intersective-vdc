import Intersective.DirectCubeDefs
import Intersective.PairedLocalWeil

/-!
# Section 3. Real cubic sums and descent at a prime power

When m > 1 every nonzero class modulo p gives a vanishing sum,
except possibly for p = 3 and m = 2. This lets us pass from a dilation
by pʲ to the next dilation. The factor in that step is exactly p.
-/
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Intersective.DirectCube
variable {p : ℕ} [hp : Fact p.Prime] {a m j : ℕ}

/-- Replacing x by -x leaves the complete sum unchanged, and conjugates
every term. -/
theorem real (a m j : ℕ) : (S p a m j).im = 0 := by
  rw [← Complex.conj_eq_iff_im, sum_formula, map_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
  rw [← AddChar.map_neg_eq_conj, Equiv.neg_apply]
  congr 1
  ring

theorem trivial_bound (a m j : ℕ) : ‖S p a m j‖ ≤ (p:ℝ)^m := by
  rw [sum_formula]
  exact (norm_sum_le _ _).trans (by simp [AddChar.norm_apply, ZMod.card])

private theorem phase (a m j : ℕ) :
    S p a m j = completeSum (C ((p:ℤ_[p])^(3*j)) * X^3) a m := by
  rw [sum_formula, completeSum]
  refine sum_congr rfl fun x _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    eval_mul,eval_C,eval_pow, eval_X,map_pow,map_natCast,map_natCast]
  rw [mul_pow,← pow_mul,mul_comm j]

theorem stable (hm : m ≤ 3*j) : S p a m j = (p:ℂ)^m := by
  rw [phase,completeSum_constant _ _ hm]

/-- Extracting the dilation lowers the modulus by exactly three powers
of p for each power extracted from the step. -/
theorem extract (hm : 3*j ≤ m) (i : ℕ) :
    S p a m (j+i) = (p:ℂ)^(3*j) * S p a (m-3*j) i := by
  rw [phase, phase, mul_add,pow_add,map_mul, mul_assoc, completeSum_extract _ _ hm]

private theorem class_zero {r : ℕ} (hr : ¬p ∣ r) (ha : IsUnit (a : ℤ_[p]))
    (hm : 1 < m) (h3 : p = 3 → 2 < m) :
    completeSum (progression (X^3) (r:ℤ_[p]) p) a m = 0 := by
  have hu : IsUnit (r:ℤ_[p]) := padicUnit_of_coprime (m:=1) (by decide)
    (by simpa using (hp.out.coprime_iff_not_dvd.mpr hr).symm)
  by_cases he : p = 3
  · have hl : LinearPhase (progression (X^3) (r:ℤ_[p]) p) 2 ((r:ℤ_[p])^3) := by
      refine ⟨0,(r:ℤ_[p])^2, C (r:ℤ_[p])*X^2 + X^3, hu.pow 2, ?_⟩
      have hp3 : (p:ℤ_[p]) = 3 := by exact_mod_cast he
      simp only [progression,map_pow, aeval_X, hp3, map_ofNat, map_zero]
      ring
    rw [progression_sum hl ha,ite_eq_right (h3 he).not_ge]
  · have h3u : IsUnit (3:ℤ_[p]) := by
      have h : ¬ p ∣ 3 := fun hd =>
        he ((Nat.prime_three.dvd_iff_eq hp.out.ne_one).mp hd).symm
      simpa using (padicUnit_of_coprime (p:=p) (a:=3) (m:=1) (by decide)
        (by simpa using (hp.out.coprime_iff_not_dvd.mpr h).symm))
    have hd : IsUnit (aeval (r:ℤ_[p]) (derivative (X^3 : ℤ[X]))) := by
      simpa [derivative_X_pow,map_ofNat] using h3u.mul (hu.pow 2)
    rw [progression_sum (simple_class _ _ hd) ha,ite_eq_right hm.not_ge]

/-- Average over the residue classes by translating the complete sum.
Only the class 0 survives. -/
private theorem classes (ha : IsUnit (a : ℤ_[p])) (hm : 1 < m) (h3 : p = 3 → 2 < m) :
    S p a m 1 = (p:ℂ) * S p a m 0 := by
  let φ := ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p)
  let f (x : ZMod (p^m)) := ZMod.stdAddChar ((a:ZMod (p^m))*x^3)
  let g (r : ZMod (p^m)) := ∑ x : ZMod (p^m), f (r + p*x)
  have hclass (r : ZMod (p^m)) : g r = if φ r = 0 then g 0 else 0 := by
    have he : φ r = (r.val:ZMod p) := by
      rw [← map_natCast φ, ZMod.natCast_zmod_val]
    simp only [he,ZMod.natCast_eq_zero_iff]
    split
    next hd =>
      obtain ⟨y,hy⟩ := hd
      have hr : r = (p:ZMod (p^m))*y := by
        rw [← Nat.cast_mul,← hy,ZMod.natCast_zmod_val]
      unfold g
      refine Fintype.sum_equiv (Equiv.addLeft (y:ZMod (p^m))) _ _ fun x => ?_
      change f (r + (p:ZMod (p^m))*x) = f (0 + (p:ZMod (p^m))*((y:ZMod (p^m))+x))
      rw [zero_add,hr,mul_add]
    next hd =>
      refine Eq.trans ?_ (class_zero hd ha hm h3)
      unfold g f completeSum
      refine sum_congr rfl fun x _ => ?_
      rw [progression_eval,map_natCast,map_natCast,map_natCast,ZMod.natCast_zmod_val,
        map_pow,aeval_X]
  have horbit (x : ZMod (p^m)) : (∑ r : ZMod p, g (x + r.val)) = g 0 := by
    rw [sum_congr rfl (fun r (_ : r ∈ univ) => hclass (x + r.val))]
    simp [add_eq_zero_iff_neg_eq]
  have htotal : (∑ x, g x) = (p:ℂ)^m * ∑ x, f x := by
    unfold g
    rw [sum_comm]
    have h (y : ZMod (p^m)) : ∑ x, f (x+p*y) = ∑ x, f x :=
      Equiv.sum_comp (Equiv.addRight _) f
    simp [h,ZMod.card]
  have hsum := sum_comm (f:=fun x : ZMod (p^m) => fun r : ZMod p => g (x + r.val))
    (s:=univ) (t:=univ)
  have ht (r : ZMod p) : ∑ x, g (x + r.val) = ∑ x, g x :=
    Equiv.sum_comp (Equiv.addRight _) g
  simp only [horbit,ht,htotal,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow] at hsum
  rw [mul_left_comm (p:ℂ)] at hsum
  have h₀ : g 0 = (p:ℂ) * ∑ x, f x := mul_left_cancel₀ (pow_ne_zero _ (NeZero.ne (p:ℂ))) hsum
  simpa [sum_formula,f,g] using h₀

/-- Recursion for the part of the dilation sequence before its last
possibly nonconstant term. -/
theorem step (ha : IsUnit (a : ℤ_[p])) (hm : 3*j+1 < m)
    (h3 : p = 3 → 3*j+2 < m) :
    S p a m (j+1) = (p:ℂ) * S p a m j := by
  have hl : 3*j ≤ m := by omega
  have hz : S p a m j = (p:ℂ)^(3*j) * S p a (m-3*j) 0 := extract hl 0
  rw [extract hl 1,hz,classes ha (by omega) (by intro he; specialize h3 he; omega),mul_left_comm]

end Intersective.DirectCube
