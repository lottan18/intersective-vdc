import Intersective.DigitSystems
import Intersective.ReductionDefs
import Mathlib.Algebra.Polynomial.Taylor

/-! # Appendix F. Reduction of a Taylor expansion modulo p -/

open Polynomial
namespace Intersective

theorem rootOfOrder.unique {p : ℕ} {h : ℤ[X]} {r s : ℕ} {z : ZMod p}
    (hr : rootOfOrder h r z) (hs : rootOfOrder h s z) : r = s := by
  rcases lt_trichotomy r s with hlt | he | hgt
  · exact (hr.2 (hs.1 _ hlt)).elim
  · exact he
  · exact (hs.2 (hr.1 _ hgt)).elim

theorem rootOfOrder.isRoot {p : ℕ} {h : ℤ[X]} {r : ℕ} {z : ZMod p}
    (hr : rootOfOrder h r z) (hr0 : 0 < r) : aeval z h = 0 := by
  simpa [jet] using hr.1 0 hr0

/-- The Hasse derivative gives exactly the coefficient of the translated polynomial. -/
theorem translated_coeff {A : Type*} [CommRing A] (h : ℤ[X]) (z : A) (i : ℕ) :
    (aeval (C z + X) h : A[X]).coeff i = aeval z (hasseDeriv i h) := by
  have hm : hasseDeriv i (h.map (algebraMap ℤ A)) =
      (hasseDeriv i h).map (algebraMap ℤ A) := by
    ext j
    simp [hasseDeriv_coeff]
  rw [aeval_eq_aeval_map (φ := algebraMap ℤ A) (Subsingleton.elim ..),
    ← comp_eq_aeval, add_comm, ← taylor_apply, taylor_coeff, hm, eval_map_algebraMap]

/-- Reducing a local expansion with a unit leading coefficient preserves
its order and identifies the first nonzero jet. -/
theorem jet_of_expansion {h : ℤ[X]} {p : ℕ} [Fact p.Prime] {z c : ℤ_[p]} {r : ℕ}
    {P : ℤ_[p][X]} (hc : IsUnit c)
    (he : aeval (C z + X) h = X^r * (C c + X * P)) :
    rootOfOrder h r (PadicInt.toZMod z) ∧ jet h r (PadicInt.toZMod z) = PadicInt.toZMod c := by
  have hcoeff (i : ℕ) : jet h i (PadicInt.toZMod z) =
      PadicInt.toZMod ((X^r * (C c + X * P)).coeff i) := by
    rw [← he, translated_coeff]
    exact aeval_algHom_apply PadicInt.toZMod.toIntAlgHom z (hasseDeriv i h)
  have hfirst : jet h r (PadicInt.toZMod z) = PadicInt.toZMod c := by
    rw [hcoeff, coeff_X_pow_mul']
    simp
  refine ⟨⟨fun i hi => ?_, hfirst ▸ ?_⟩, hfirst⟩
  · rw [hcoeff, coeff_X_pow_mul', ite_eq_right hi.not_ge, map_zero]
  · exact (hc.map PadicInt.toZMod).ne_zero

end Intersective
