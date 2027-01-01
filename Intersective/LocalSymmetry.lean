import Intersective.ReductionDefs
import Mathlib.NumberTheory.Padics.Hensel

/-! Section 7 and Appendix G. Rescaling the leading coefficient and
lifting an opposite pair. All coefficients and scalings here live in ℤ_[p]. -/
noncomputable section
open Polynomial
namespace Intersective

variable {p : ℕ} [Fact p.Prime] {h : ℤ[X]}

lemma residue_zero_iff_small {x : ℤ_[p]} :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]

lemma residue_ne_zero_iff_unit {x : ℤ_[p]} :
    PadicInt.toZMod x ≠ 0 ↔ IsUnit x := by
  rw [ne_eq, residue_zero_iff_small, ← PadicInt.not_isUnit_iff, not_not]

/-- The leading term after replacing X by uX. -/
lemma scale_expansion {z c : ℤ_[p]} {r : ℕ} {P : ℤ_[p][X]}
    (he : aeval (C z + X) h = X^r * (C c + X * P)) (u : ℤ_[p]) :
    ∃ L : ℤ_[p][X], aeval (C z + C u * X) h =
      C (c * u^r) * X^r + X^(r+1) * L := by
  let φ := compRingHom (C u * X)
  have hX : φ X = C u * X := X_comp
  have hC (a : ℤ_[p]) : φ (C a) = C a := C_comp
  have hh : aeval (φ (C z + X)) h = φ (aeval (C z + X) h) :=
    aeval_algHom_apply φ.toIntAlgHom _ _
  rw [he, map_add, hC, hX, map_mul, map_pow, hX, map_add, hC, map_mul, hX] at hh
  refine ⟨C u ^ (r+1) * φ P, ?_⟩
  rw [hh, map_mul, map_pow, mul_pow, pow_succ, pow_succ]
  ring

/-- Uniqueness of the first nonzero coefficient and its index. -/
lemma leading_unique {A : Type*} [CommRing A] {r s : ℕ} {a b : A}
    {P Q : A[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : C a * X^r + X^(r+1) * P = C b * X^s + X^(s+1) * Q) :
    r = s ∧ a = b := by
  have hc (i : ℕ) := congrArg (fun f : A[X] => f.coeff i) he
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow_mul'] at hc
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · have hr := hc r
    simp [hlt.ne, show ¬s+1 ≤ r by omega] at hr
    exact (ha hr).elim
  · exact ⟨rfl,by simpa using hc r⟩
  · have hs := hc s
    simp [hgt.ne, show ¬r+1 ≤ s by omega] at hs
    exact (hb hs.symm).elim

theorem expansion_root {z u c : ℤ_[p]} {r : ℕ} (hr : 0 < r) {P : ℤ_[p][X]}
    (he : aeval (C z + C u * X) h = C c * X^r + X^(r+1) * P) :
    aeval z h = 0 := by
  let φ := evalRingHom (0 : ℤ_[p])
  have hh : aeval (φ (C z + C u * X)) h = φ (aeval (C z + C u * X) h) :=
    aeval_algHom_apply φ.toIntAlgHom _ _
  simpa [φ, zero_pow hr.ne'] using hh.trans (congrArg φ he)

private lemma valuation_of_unit {a : ℤ_[p]} (ha : IsUnit a) : a.valuation = 0 := by
  by_contra he
  have h := congrArg PadicInt.toZMod (PadicInt.unitCoeff_spec ha.ne_zero)
  simp [zero_pow he] at h
  exact (residue_ne_zero_iff_unit.mpr ha) h

/-- Strip the common p-power from two opposite leading terms. -/
theorem units_of_opposite {a b u v : ℤ_[p]} {r s : ℕ} (ha : IsUnit a) (hb : IsUnit b)
    (hu : u ≠ 0) (hv : v ≠ 0) (he : a * u^r = -(b * v^s)) :
    ∃ U V : ℤ_[p], IsUnit U ∧ IsUnit V ∧ a * U^r = -(b * V^s) := by
  let U : ℤ_[p] := PadicInt.unitCoeff hu
  let V : ℤ_[p] := PadicInt.unitCoeff hv
  have hU : IsUnit U := (PadicInt.unitCoeff hu).isUnit
  have hV : IsUnit V := (PadicInt.unitCoeff hv).isUnit
  have hu' : u = U * (p:ℤ_[p]) ^ u.valuation := PadicInt.unitCoeff_spec hu
  have hv' : v = V * (p:ℤ_[p]) ^ v.valuation := PadicInt.unitCoeff_spec hv
  have hval := congrArg PadicInt.valuation he
  rw [PadicInt.valuation_mul ha.ne_zero (pow_ne_zero r hu), ← neg_mul,
    PadicInt.valuation_mul hb.neg.ne_zero (pow_ne_zero s hv), valuation_of_unit ha,
    valuation_of_unit hb.neg, PadicInt.valuation_pow, PadicInt.valuation_pow,
    zero_add,zero_add] at hval
  have he' : (a * U^r) * (p:ℤ_[p])^(r*u.valuation) =
      -(b * V^s) * (p:ℤ_[p])^(r*u.valuation) := by
    calc
      _ = a * u^r := by
        conv_rhs => rw [hu']
        rw [mul_pow, ← pow_mul, mul_comm u.valuation r, mul_assoc]
      _ = -(b * v^s) := he
      _ = _ := by
        conv_lhs => rw [hv']
        rw [hval, mul_pow, ← pow_mul, mul_comm v.valuation s, neg_mul, mul_assoc]
  have hp : (p:ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact ⟨U,V,hU,hV,mul_right_cancel₀ (pow_ne_zero _ hp) he'⟩

/-- The derivative r a U^(r−1) is a unit, so Hensel corrects the first
scaling factor within its original residue class. -/
theorem correct_unit {a b U : ℤ_[p]} {r : ℕ} (hr : 1 ≤ r) (hlt : r < p)
    (ha : IsUnit a) (hu : IsUnit U)
    (he : PadicInt.toZMod (a * U^r + b) = 0) :
    ∃ u : ℤ_[p], IsUnit u ∧ PadicInt.toZMod u = PadicInt.toZMod U ∧ a * u^r + b = 0 := by
  let f : ℤ_[p][X] := C a * X^r + C b
  have hf (x : ℤ_[p]) : aeval x f = a * x^r + b := by simp [f]
  have hunit : IsUnit (r:ℤ_[p]) := by
    rw [← residue_ne_zero_iff_unit, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hr hlt
  have hd : ‖aeval U f.derivative‖ = 1 := by
    rw [← PadicInt.isUnit_iff]
    simpa [f, derivative_C_mul, derivative_X_pow] using ha.mul (hunit.mul (hu.pow (r-1)))
  have h0 : ‖aeval U f‖ < ‖aeval U f.derivative‖^2 := by
    rw [hd, one_pow, hf]
    exact residue_zero_iff_small.mp he
  obtain ⟨u,hroot,hnear,_⟩ := hensels_lemma h0
  rw [hd, ← residue_zero_iff_small, map_sub, sub_eq_zero] at hnear
  exact ⟨u, residue_ne_zero_iff_unit.mp (hnear ▸ residue_ne_zero_iff_unit.mpr hu),
    hnear, (hf u).symm.trans hroot⟩

end Intersective
