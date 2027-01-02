import Intersective.ProgressionPairs
import Mathlib.Algebra.Polynomial.Roots

/-!
# The monomial estimate for the transition average

Here Weil's estimate for a monomial follows from elementary orthogonality.
Center the multiplicity of each power by subtracting one. Its squared norm
is at most (p-1)(d-1). Its Fourier transform is constant on nonzero dth
powers, so Cauchy–Schwarz gives the factor (d-1)√p.
-/

noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Intersective.Paired
variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

private def mult (d : ℕ) (x : ZMod p) : ℝ := #{t : ZMod p | t^d = x}

private theorem mult_zero (hd : 0 < d) : mult d (0 : ZMod p) = 1 := by
  have hz : univ.filter (fun x : ZMod p => x ^ d = 0) = ({0} : Finset (ZMod p)) := by
    ext x
    simp [pow_eq_zero_iff hd.ne']
  rw [mult, hz, card_singleton, Nat.cast_one]

private theorem sum_mult (d : ℕ) (f : ZMod p → ℂ) :
    ∑ x, (mult d x : ℂ) * f x = ∑ t, f (t^d) := by
  rw [← sum_fiberwise univ (fun t : ZMod p => t^d) (fun t => f (t^d))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr (s₂ := univ.filter (fun t : ZMod p => t^d = x)) rfl
    (g := fun _ => f x) (fun _ ht => by rw [(mem_filter.mp ht).2])]
  simp [mult]

private theorem mult_le (hd : 0 < d) (x : ZMod p) : mult d x ≤ d := by
  unfold mult
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) ((Multiset.toFinset_card_le _).trans
    (card_roots_X_pow_sub_C hd x))
  intro t ht
  rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hd _), IsRoot.def]
  simp [(mem_filter.mp ht).2]

private theorem mult_sum (d : ℕ) :
    ∑ x : ZMod p, mult d x = (p : ℝ) := by
  apply Complex.ofReal_inj.mp
  simpa using sum_mult d (fun _ : ZMod p => 1)

private theorem variance (hd : 0 < d) :
    (∑ x : ZMod p, (mult d x - 1)^2) ≤ ((p:ℝ)-1) * ((d:ℝ)-1) := by
  have hs : (∑ x : ZMod p, mult d x ^ 2) ≤ ((p:ℝ)-1) * (d:ℝ) + 1 := by
    let s := (univ : Finset (ZMod p)).erase 0
    have he : ∑ x ∈ s, mult d x = (p:ℝ)-1 := by
      rw [← mult_sum (p := p) d, ← sum_erase_add _ _ (mem_univ (0 : ZMod p)),
        mult_zero hd, add_sub_cancel_right]
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), mult_zero hd, one_pow,
      ← he, sum_mul]
    exact add_le_add_left (sum_le_sum fun x _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mult_le hd x) (by unfold mult; positivity)) _
  simp_rw [sub_sq, mul_one, sum_add_distrib, sum_sub_distrib, ← mul_sum, mult_sum]
  simp only [one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  linarith

private def transform (b : ZMod p) (f : ZMod p → ℝ) (a : ZMod p) : ℂ :=
  ∑ x, (f x : ℂ) * ZMod.stdAddChar (a * (b*x))

private theorem orthogonal {b : ZMod p} (hb : b ≠ 0) (x : ZMod p) :
    (∑ a, ZMod.stdAddChar (a * (b*x))) = if x = 0 then (p:ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  simp [hb]

private theorem parseval {b : ZMod p} (hb : b ≠ 0) (f : ZMod p → ℝ) :
    (∑ a, ‖transform b f a‖ ^ 2) = (p:ℝ) * ∑ x, f x ^ 2 := by
  have h (a : ZMod p) : (↑(‖transform b f a‖^2) : ℂ) =
      ∑ x, ∑ y, ((f x:ℂ) * f y) * ZMod.stdAddChar (a * (b*(x-y))) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', transform, map_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
      mul_sub, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonal hb, sub_eq_zero]
  simp [mul_ite, sq, mul_comm]

private theorem transform_pow {b : ZMod p} (hb : b ≠ 0) (d : ℕ) {a : ZMod p} (ha : a ≠ 0) :
    transform b (fun x => mult d x - 1) a =
      ∑ t, ZMod.stdAddChar (a * (b*t^d)) := by
  simp only [transform, Complex.ofReal_sub, Complex.ofReal_one, sub_mul,
    sum_sub_distrib, one_mul]
  rw [sum_mult d (fun x => ZMod.stdAddChar (a * (b*x)))]
  have hz : (∑ x, ZMod.stdAddChar (a * (b*x))) = 0 := by
    simp_rw [← mul_assoc, mul_comm (a*b)]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
    simp [ha,hb]
  rw [hz, sub_zero]


private theorem correlate {b : ZMod p} (hb : b ≠ 0) (hd : 0 < d) :
    let f := fun x : ZMod p => mult d x - 1
    ∑ a, (f a : ℂ) * transform b f a =
      ((p:ℂ)-1) * ∑ t, ZMod.stdAddChar (b * t^d) := by
  intro f
  have hzero : transform b f 0 = 0 := by
    simp [transform, f, sum_sub_distrib, ← Complex.ofReal_sum, mult_sum]
  have htotal : (∑ a, transform b f a) = 0 := by
    unfold transform
    rw [sum_comm]
    simp_rw [← mul_sum, orthogonal hb]
    simp [mul_ite, f, mult_zero hd]
  have he (u : ZMod p) (hu : u ≠ 0) :
      transform b f (u^d) = ∑ t, ZMod.stdAddChar (b * t^d) := by
    rw [show f = _ from rfl, transform_pow hb _ (pow_ne_zero d hu)]
    refine Fintype.sum_equiv (isUnit_iff_ne_zero.mpr hu).unit.mulLeft _ _ fun t => ?_
    change _ = ZMod.stdAddChar (b * (u*t)^d)
    rw [mul_pow, mul_left_comm]
  simp only [show ∀ a, (f a : ℂ) = (mult d a:ℂ)-1 by intro; simp [f], sub_mul,
    sum_sub_distrib, one_mul]
  rw [sum_mult d (transform b f), htotal, sub_zero, ← sum_erase_add _ _ (mem_univ (0:ZMod p)),
    zero_pow hd.ne', hzero, add_zero, sum_congr rfl (fun t ht => he t (mem_erase.mp ht).1)]
  simp [card_erase_of_mem, Nat.cast_sub hp.out.one_le, sub_mul]

theorem monomial_weil {b : ZMod p} (hb : b ≠ 0) (hd : 0 < d) :
    ‖∑ t, ZMod.stdAddChar (b * t^d)‖ ≤ ((d:ℝ)-1) * Real.sqrt p := by
  let f := fun x : ZMod p => mult d x - 1
  have H := correlate hb hd
  change ∑ a, (f a : ℂ) * transform b f a =
      ((p:ℂ)-1) * ∑ t, ZMod.stdAddChar (b * t^d) at H
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp0 := sub_pos.mpr hp1
  have hd0 := sub_nonneg.mpr hd1
  apply le_of_mul_le_mul_left _ hp0
  have hnorm : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
    simpa using Complex.norm_of_nonneg hp0.le
  rw [← hnorm, ← norm_mul, ← H, hnorm]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp_rw [sq_abs]
  rw [parseval hb]
  have hv : ∑ x, f x ^ 2 ≤ ((p:ℝ)-1)*((d:ℝ)-1) := variance hd
  refine (mul_le_mul hv (mul_le_mul_of_nonneg_left hv (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

/-- Restricting t to the units loses at most one. -/
theorem monomial_units {b : ZMod p} (hb : b ≠ 0) (hd : 0 < d) :
    ‖∑ t : (ZMod p)ˣ, ZMod.stdAddChar (b * (t : ZMod p)^d)‖ ≤
      ((d:ℝ)-1) * Real.sqrt p + 1 := by
  let g := fun t : ZMod p => ZMod.stdAddChar (b * t^d)
  have he : (∑ t : (ZMod p)ˣ, g t) = ∑ t ∈ univ.erase 0, g t := by
    refine sum_bij (fun t _ => (t : ZMod p)) (fun t _ => mem_erase.mpr ⟨t.ne_zero,mem_univ _⟩)
      (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
    intro t ht
    exact ⟨(isUnit_iff_ne_zero.mpr (mem_erase.mp ht).1).unit, mem_univ _, rfl⟩
  change ‖∑ t : (ZMod p)ˣ, g t‖ ≤ _
  rw [he, eq_sub_of_add_eq (sum_erase_add _ g (mem_univ (0:ZMod p)))]
  exact (norm_sub_le _ _).trans (add_le_add (monomial_weil hb hd) (by simp [g]))

end Intersective.Paired
