import Intersective.ReductionDefs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
## §7. The progression sum

After a p-adic change of variables the phase is constant modulo pᵈ
and linear modulo p^(d+1), with a unit linear coefficient after
division by pᵈ. Translating by p^(m−d−1) realizes the orthogonality
argument on each orbit when m > d.
-/
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Intersective
variable {p : ℕ} [hp : Fact p.Prime]

/-- Reduction of the complete sum to the finite ring modulo p^m. -/
def completeSum (F : ℤ_[p][X]) (a : ℤ_[p]) (m : ℕ) : ℂ :=
  ∑ x : ZMod (p^m), ZMod.stdAddChar
    (PadicInt.toZModPow m a * eval x (F.map (PadicInt.toZModPow m)))

/-- The phase on one progression, including the option of a unit times p^f
as step. -/
def progression (h : ℤ[X]) (r step : ℤ_[p]) : ℤ_[p][X] :=
  aeval (C r + C step * X) h

/-- The Taylor condition in the progression lemma. We retain the constant
term only modulo p^d, allowing the harmless constant correction w. -/
def LinearPhase (F : ℤ_[p][X]) (d : ℕ) (c : ℤ_[p]) : Prop :=
  ∃ (w b : ℤ_[p]) (R : ℤ_[p][X]), IsUnit b ∧
    F = C c + C ((p : ℤ_[p])^d) * (C w + C b * X + C (p : ℤ_[p]) * R)

omit hp in
lemma primePow_zero {m d : ℕ} (h : m ≤ d) : (p : ZMod (p^m))^d = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h

lemma primePow_ne_zero {m d : ℕ} (h : d < m) : (p : ZMod (p^m))^d ≠ 0 := by
  rw [ne_eq, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff,
    Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]
  exact h.not_ge

/-- A translation of the summation variable which adds a fixed nonzero
increment to the phase forces the sum to vanish. -/
theorem completeSum_zero_of_shift {F : ℤ_[p][X]} {a : ℤ_[p]} {m : ℕ}
    (ha : IsUnit a) {t u : ZMod (p^m)} (hu : u ≠ 0)
    (hs : ∀ x : ZMod (p^m), eval (x+t) (F.map (PadicInt.toZModPow m)) =
      eval x (F.map (PadicInt.toZModPow m)) + u) : completeSum F a m = 0 := by
  let Y := fun x : ZMod (p^m) => ZMod.stdAddChar
    (PadicInt.toZModPow m a * eval x (F.map (PadicInt.toZModPow m)))
  let z := ZMod.stdAddChar (PadicInt.toZModPow m a * u)
  have hz : z ≠ 1 := by
    intro he
    have h0 := ZMod.injective_stdAddChar (he.trans (AddChar.map_zero_eq_one _).symm)
    exact hu ((ha.map (PadicInt.toZModPow m)).mul_right_eq_zero.mp h0)
  have hshift (x : ZMod (p^m)) : Y (x+t) = Y x * z := by
    unfold Y z
    rw [hs, mul_add, AddChar.map_add_eq_mul]
  change ∑ x, Y x = 0
  have hsum : (∑ x, Y x) * z = ∑ x, Y x := by
    rw [sum_mul]
    simp_rw [← hshift]
    exact Equiv.sum_comp (Equiv.addRight t) Y
  by_contra hn
  exact hz (mul_left_cancel₀ hn (hsum.trans (mul_one _).symm))

/-- The progression sum in (7.17), with a p-adic unit numerator. -/
theorem progression_sum {F : ℤ_[p][X]} {d : ℕ} {c a : ℤ_[p]}
    (h : LinearPhase F d c) (ha : IsUnit a) (m : ℕ) :
    completeSum F a m = if m ≤ d then
      (p : ℂ)^m * ZMod.stdAddChar (PadicInt.toZModPow m (a*c)) else 0 := by
  obtain ⟨w,b,R,hb,rfl⟩ := h
  split
  next hmd =>
    unfold completeSum
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    simp only [eval_add, eval_mul, eval_C, map_pow, map_natCast, primePow_zero hmd,
      zero_mul, add_zero, sum_const,
      card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow, map_mul]
  next hmd =>
    have hm : d < m := by omega
    let l := m-d-1
    have hl : d+l+1 = m := by unfold l; omega
    apply completeSum_zero_of_shift ha (t := (p : ZMod (p^m))^l)
      (u := (p : ZMod (p^m))^(d+l) * PadicInt.toZModPow m b)
      (by rw [ne_eq, (hb.map _).mul_left_eq_zero]; exact primePow_ne_zero (by omega))
    intro x
    let A := R.map (PadicInt.toZModPow m)
    let y := (p : ZMod (p^m))^l
    obtain ⟨e,he⟩ := sub_dvd_eval_sub (x+y) x A
    rw [add_sub_cancel_left, sub_eq_iff_eq_add] at he
    have h0 : (p : ZMod (p^m))^d * p * y = 0 := by
      unfold y
      rw [← pow_succ, ← pow_add]
      exact primePow_zero (by omega)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      eval_add, eval_mul, eval_C, eval_X]
    simp only [map_pow, map_natCast, pow_add]
    rw [he]
    unfold y at h0
    unfold y
    linear_combination e * h0

/-- Opposite leading values and the same cutoff d imply conjugacy for
every prime-power modulus. -/
theorem conjugate_progressions {F G : ℤ_[p][X]} {d : ℕ} {c a : ℤ_[p]}
    (hF : LinearPhase F d c) (hG : LinearPhase G d (-c)) (ha : IsUnit a) (m : ℕ) :
    completeSum F a m = conj (completeSum G a m) := by
  rw [progression_sum hF ha, progression_sum hG ha]
  split
  · rw [map_mul (starRingEnd ℂ), map_pow (starRingEnd ℂ), Complex.conj_natCast, mul_neg, map_neg, ZMod.stdAddChar_apply,
      ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    simp
  · simp

end Intersective
