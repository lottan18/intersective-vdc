import Intersective.SeriesConverse
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # Odd polynomials and the non-example in §8 -/

open Polynomial
noncomputable section
namespace Intersective

variable {h : ℤ[X]} {p : ℕ} [Fact p.Prime] {a : ℤ} {Q : ℕ}

/-- A translate of a nonzero polynomial remains nonzero as a series. -/
lemma translated_series_ne_zero (hn : h ≠ 0) (z : ℤ_[p]) :
    aeval (PowerSeries.C z + PowerSeries.X) h ≠ 0 := by
  rw [SeriesExpansion.translate, aeval_def]
  change eval₂ PowerSeries.C PowerSeries.X _ ≠ _
  rw [eval₂_C_X_eq_coe, ne_eq, Polynomial.coe_eq_zero_iff,
    ← aeval_map_algebraMap ℤ_[p], ← comp_eq_aeval, add_comm, ← taylor_apply]
  exact (map_ne_zero_iff _ (taylor_injective _)).mpr
    ((Polynomial.map_ne_zero_iff (by exact Int.cast_injective)).mpr hn)

/-- Oddness gives precisely the two paths from the introduction. -/
theorem odd_series_paths (hn : h ≠ 0) (ho : h.comp (-X) = -h) :
    OppositeSeries h (PowerSeries.X (R := ℤ_[p])) (-PowerSeries.X) := by
  have h0 : h.eval 0 = 0 := by
    have he := congrArg (eval 0) ho
    simp only [eval_comp,eval_neg,eval_X,neg_zero] at he
    exact neg_eq_self.mp he.symm
  have hz : aeval (0 : ℤ_[p]) h = 0 := by
    simpa [h0] using aeval_algebraMap_apply_eq_algebraMap_eval (A := ℤ_[p]) (0 : ℤ) h
  have he := congrArg (aeval (PowerSeries.X (R := ℤ_[p]))) ho
  rw [aeval_comp,map_neg,aeval_X,map_neg] at he
  refine ⟨by simpa using hz, by simpa using hz, by rw [he,neg_neg],?_⟩
  simpa using translated_series_ne_zero hn (0 : ℤ_[p])

theorem odd_series_strong (hn : h ≠ 0) (ho : h.comp (-X) = -h) : SeriesStrongSymmetry h :=
  fun _ _ => ⟨_,_,odd_series_paths hn ho⟩

def cubic (Q : ℕ) : ℤ[X] := X ^ 2 * (C (Q : ℤ) * X + 1)

@[simp] theorem cubic_eval (Q : ℕ) (x : ℤ) : (cubic Q).eval x = x^2 * (Q*x+1) := by
  simp [cubic]

theorem cubic_intersective (Q : ℕ) : Counting.IsIntersective (cubic Q) :=
  fun _ _ => ⟨0, by simp⟩

theorem cubic_series_of_not_dvd (hq : ¬ p ∣ Q) : SeriesSymmetricAt (cubic Q) p := by
  have hQ : IsUnit (Q : ℤ_[p]) := by
    rw [← residue_ne_zero_iff_unit, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact hq
  obtain ⟨b,hb⟩ := hQ.exists_right_inv
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (show (Q : ℤ_[p]) * b ≠ 0 by rw [hb]; simp)
  apply seriesSymmetricAt_of_simple_root (z := -b)
  · simp [cubic,hb]
  · simpa [cubic,derivative_mul,hb] using mul_ne_zero (pow_ne_zero 2 hb0) hQ.ne_zero

/-- If p divides Q, then the double root at zero is the only p-adic root. -/
theorem cubic_root_of_dvd (hq : p ∣ Q) {z : ℤ_[p]} (hz : aeval z (cubic Q) = 0) :
    z = 0 := by
  have hQ := (ZMod.natCast_eq_zero_iff Q p).mpr hq
  have hu : IsUnit ((Q : ℤ_[p]) * z + 1) := by
    rw [← residue_ne_zero_iff_unit,map_add,map_mul,map_natCast,hQ,map_one,zero_mul,zero_add]
    exact one_ne_zero
  have he : z^2 * ((Q : ℤ_[p]) * z + 1) = 0 := by simpa [cubic] using hz
  by_contra hz0
  exact mul_ne_zero (pow_ne_zero 2 hz0) hu.ne_zero he

/-- The leading coefficient must be the square of the first nonzero
coefficient of the path itself. -/
lemma cubic_first_square (hq : p ∣ Q) {z u c : ℤ_[p]} {k : ℕ} {P : ℤ_[p][X]}
    (hu : u ≠ 0) (hc : c ≠ 0) (hk : 0 < k)
    (he : aeval (C z + C u * X) (cubic Q) = C c * X^k + X^(k+1)*P) : c = u^2 := by
  have hz := cubic_root_of_dvd hq (expansion_root hk he)
  subst z
  have h0 : aeval (C (0 : ℤ_[p]) + X) (cubic Q) =
      X^2 * (C 1 + X * C (Q : ℤ_[p])) := by
    simp [cubic,add_comm,mul_comm]
  obtain ⟨R,hR⟩ := scale_expansion h0 u
  rw [one_mul] at hR
  exact (leading_unique hc (pow_ne_zero _ hu) (he.symm.trans hR)).2

/-- The obstruction for squares, after removing the common p-adic valuation. -/
theorem no_opposite_squares (hp : p % 4 = 3) {u v : ℤ_[p]}
    (hu : u ≠ 0) (hv : v ≠ 0) (he : u^2 = -(v^2)) : False := by
  obtain ⟨U,V,hU,hV,hUV⟩ := units_of_opposite (r := 2) (s := 2) isUnit_one isUnit_one hu hv
    (by simpa using he)
  rw [one_mul,one_mul] at hUV
  have hres := congrArg PadicInt.toZMod hUV
  rw [map_pow,map_neg,map_pow] at hres
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_one
    (y := PadicInt.toZMod U / PadicInt.toZMod V) _ hp
  rw [div_pow,hres,neg_div,div_self (pow_ne_zero _ (residue_ne_zero_iff_unit.mpr hV))]

/-- A prime dividing Q that is 3 modulo 4 obstructs symmetry at that prime. -/
theorem cubic_bad_of_dvd (hp : p % 4 = 3) (hq : p ∣ Q) :
    ¬ SeriesSymmetricAt (cubic Q) p := by
  intro hs
  obtain ⟨z,w,u,v,c,hu,hv,hc,r,s,hr,hs,P,R,hP,hR⟩ := hs.toSymmetricAt
  rw [← neg_mul, ← map_neg] at hR
  have he := cubic_first_square hq hu hc hr hP
  have he' := cubic_first_square hq hv (neg_ne_zero.mpr hc) hs hR
  exact no_opposite_squares hp hu hv (by rw [← he,← he',neg_neg])

theorem cubic_not_series_strong (hp : p % 4 = 3) (hq : p ∣ Q) :
    ¬ SeriesStrongSymmetry (cubic Q) :=
  fun hs => cubic_bad_of_dvd hp hq (hs p)

/-- The non-example h(X)=X²(3X+1) in §8. -/
theorem cubic_three_example :
    Counting.IsIntersective (cubic 3) ∧ SeriesSymmetry (cubic 3) ∧
      ¬ SeriesStrongSymmetry (cubic 3) := by
  refine ⟨cubic_intersective _,⟨3,?_⟩,cubic_not_series_strong (p := 3) (by decide) dvd_rfl⟩
  intro p hp h3
  exact cubic_series_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) h3)

end Intersective
