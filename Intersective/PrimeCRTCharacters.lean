import Intersective.PrimeCRT
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas

/-! # Appendix B. Expansion over the Dirichlet characters

We use the uniform probability measure on the units, so the principal
coefficient is exactly the unit mean. Orthogonality gives inversion on
the units, Parseval, and the required bound on the sum of absolute values.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Intersective.Shifted

variable {M q d : ℕ} {a : ℤ}

/-- A Fourier coefficient for the character group of the units. -/
def hat (f : ZMod M → ℂ) (χ : DirichletCharacter ℂ M) : ℂ :=
  unitMean M fun x => f x * conj (χ x)

theorem hat_one [NeZero M] (f : ZMod M → ℂ) :
    hat f 1 = unitMean M f := by
  simp only [hat, unitMean_eq_sum, MulChar.one_apply_coe, map_one, mul_one]

private theorem conj_char [NeZero M] (χ : DirichletCharacter ℂ M)
    {x : ZMod M} (hx : IsUnit x) : conj (χ x) = χ x⁻¹ := by
  rw [← Complex.star_def, MulChar.star_apply', MulChar.inv_apply_eq_inv']
  exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, ZMod.mul_inv_of_unit _ hx, map_one])

theorem hat_inversion [NeZero M] (f : ZMod M → ℂ) {x : ZMod M} (hx : IsUnit x) :
    ∑ χ : DirichletCharacter ℂ M, hat f χ * χ x = f x := by
  obtain ⟨u,rfl⟩ := hx
  have hφ : (M.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  simp only [hat, unitMean_eq_sum, div_mul_eq_mul_div, sum_mul, mul_assoc, ← sum_div]
  rw [sum_comm, sum_eq_single u]
  · simp_rw [← mul_sum, conj_char _ u.isUnit, DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
    simp [hφ]
  · intro v _ hv
    simp_rw [← mul_sum, conj_char _ v.isUnit, DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit]
    rw [ite_eq_right (fun e => hv (Units.ext e)), mul_zero]
  · simp

theorem hat_inversion_all [NeZero M] (f : ZMod M → ℂ) (x : ZMod M) :
    ∑ χ : DirichletCharacter ℂ M, hat f χ * χ x = if IsUnit x then f x else 0 := by
  split
  next h => exact hat_inversion f h
  next h => simp only [MulChar.map_nonunit _ h, mul_zero, sum_const_zero]

theorem hat_parseval [NeZero M] (f : ZMod M → ℂ) :
    ((∑ χ : DirichletCharacter ℂ M, ‖hat f χ‖^2 : ℝ) : ℂ) =
      unitMean M (fun x => ((‖f x‖^2 : ℝ) : ℂ)) := by
  have hc (χ : DirichletCharacter ℂ M) : conj (hat f χ) =
      (∑ x : (ZMod M)ˣ, conj (f x) * χ (x : ZMod M)) / (M.totient : ℂ) := by
    simp [hat,unitMean_eq_sum]
  have hn (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sum, unitMean_eq_sum]
  simp only [hn, hc, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp_rw [mul_comm (conj (f (x : ZMod M))), ← mul_assoc, ← sum_mul, hat_inversion f x.isUnit]

/-- The coefficients c_χ of the d-th summand. -/
def c (a : ℤ) (q d : ℕ) (χ : DirichletCharacter ℂ (d.lcm q)) : ℂ :=
  hat (amp a q d) χ

theorem c_one (hq : 0 < q) (hd : Squarefree d) : c a q d 1 = principal a q d := by
  let : NeZero (d.lcm q) := ⟨Nat.lcm_ne_zero hd.ne_zero hq.ne'⟩
  simp only [c, hat_one, principal, coeff, Complex.ofReal_sub, Complex.ofReal_one]
  rfl

/-- Exact second moment, including the vanishing at even d. -/
theorem c_parseval (hq : 0 < q) (hd : Squarefree d) :
    ∑ χ : DirichletCharacter ℂ (d.lcm q), ‖c a q d χ‖^2 =
      ∏ p ∈ d.primeFactors, variance p := by
  let : NeZero (d.lcm q) := ⟨Nat.lcm_ne_zero hd.ne_zero hq.ne'⟩
  apply Complex.ofReal_injective
  exact (hat_parseval _).trans (amp_sq_mean hq hd)

theorem c_l2 (hq : 0 < q) (hd : Squarefree d) :
    ∑ χ : DirichletCharacter ℂ (d.lcm q), ‖c a q d χ‖^2 ≤
      5 ^ d.primeFactors.card / (d : ℝ) := by
  rw [c_parseval hq hd]
  exact prod_variance_le hd

theorem c_l1 (hq : 0 < q) (hd : Squarefree d) :
    ∑ χ : DirichletCharacter ℂ (d.lcm q), ‖c a q d χ‖ ≤
      Real.sqrt ((d.lcm q : ℕ) * (5 : ℝ) ^ d.primeFactors.card / d) := by
  let M := d.lcm q
  let : NeZero M := ⟨Nat.lcm_ne_zero hd.ne_zero hq.ne'⟩
  apply Real.le_sqrt_of_sq_le
  have hs := sum_mul_sq_le_sq_mul_sq (univ : Finset (DirichletCharacter ℂ M))
    (fun _ => (1 : ℝ)) (fun χ => ‖c a q d χ‖)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hs
  refine hs.trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.totient_le M))
    (c_l2 hq hd) (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

end Intersective.Shifted
