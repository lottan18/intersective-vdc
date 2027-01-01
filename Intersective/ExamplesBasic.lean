import Intersective.SeriesConverse
import Intersective.ReductionFactors
import Intersective.LocalWeights
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # Squares of intersective polynomials -/
noncomputable section
open Polynomial Filter
namespace Intersective.Examples

theorem intersective_of_integer_root {h : ℤ[X]} {z : ℤ} (hz : h.eval z = 0) :
    Counting.IsIntersective h :=
  fun _ _ => ⟨z,hz.symm ▸ dvd_zero _⟩

/-- An opposite pair of nonzero squares in ℤₚ[[t]] is impossible for
p congruent to three modulo four. This also covers arbitrary square
polynomials by applying it after substitution. -/
theorem square_bad_at (f : ℤ[X]) {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    ¬ SeriesSymmetricAt (f^2) p := by
  rintro ⟨x,y,_,_,he,hn⟩
  rw [map_pow,map_pow] at he
  rw [map_pow] at hn
  have hx : aeval x f ≠ 0 := fun hz => hn (by simp [hz])
  have hy : aeval y f ≠ 0 := fun hz => hn (by simp [he,hz])
  let U := (aeval x f).divXPowOrder
  let V := (aeval y f).divXPowOrder
  have hu : PowerSeries.constantCoeff U ≠ 0 :=
    PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hx
  have hv : PowerSeries.constantCoeff V ≠ 0 :=
    PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hy
  have hx' : PowerSeries.X ^ (aeval x f).order.toNat * U = aeval x f :=
    PowerSeries.X_pow_order_mul_divXPowOrder
  have hy' : PowerSeries.X ^ (aeval y f).order.toNat * V = aeval y f :=
    PowerSeries.X_pow_order_mul_divXPowOrder
  rw [← hx',← hy',mul_pow,mul_pow,← pow_mul,← pow_mul,← mul_neg] at he
  obtain ⟨_,h0⟩ := SeriesExpansion.compare
    (by rw [map_pow]; exact pow_ne_zero _ hu)
    (by rw [map_neg,map_pow]; exact neg_ne_zero.mpr (pow_ne_zero _ hv)) he
  rw [map_pow,map_neg,map_pow] at h0
  obtain ⟨u,v,_,hv',hUV⟩ := units_of_opposite (r := 2) (s := 2)
    isUnit_one isUnit_one hu hv (by simpa using h0)
  have hmod := congrArg PadicInt.toZMod hUV
  simp only [one_mul,map_neg,map_pow] at hmod
  have hv₀ := residue_ne_zero_iff_unit.mpr hv'
  apply quadraticChar_neg_one_iff_not_isSquare.mp (quadraticChar_minus_one p hp)
  refine ⟨PadicInt.toZMod u / PadicInt.toZMod v,?_⟩
  rw [← sq,div_pow,hmod,neg_div,div_self (pow_ne_zero _ hv₀)]

theorem square_no_symmetry (f : ℤ[X]) : ¬ SeriesSymmetry (f^2) := by
  rintro ⟨N,hN⟩
  obtain ⟨p,hp,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (q := 4) (a := ((3:ℕ) : ZMod 4)) ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide)) N
  let : Fact p.Prime := ⟨hprime⟩
  have h3 : p % 4 = 3 := by simpa only [ZMod.val_natCast] using congrArg ZMod.val hmod
  exact square_bad_at f h3 (hN p hp)

theorem square_of_intersective {f : ℤ[X]} (hi : Counting.IsIntersective f) :
    Counting.IsIntersective (f^2) ∧ ¬ SeriesSymmetry (f^2) ∧ ¬ SeriesStrongSymmetry (f^2) := by
  refine ⟨?_,square_no_symmetry f,fun h => square_no_symmetry f ⟨0,fun p _ _ => h p⟩⟩
  intro q hq
  obtain ⟨x,hx⟩ := hi q hq
  exact ⟨x,by rw [eval_pow]; exact dvd_pow hx (by decide)⟩

end Intersective.Examples
