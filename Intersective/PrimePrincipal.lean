import Intersective.PrimePrincipalBands
import Intersective.PrimeExplicitSpecs
import Mathlib.NumberTheory.Chebyshev

/-! # The basepoint in the principal explicit formula

Use the same truncation height N at x and at 2. Subtracting these
estimates gives the zero sum with numerator x^ρ − 2^ρ. The zeros are
indexed with multiplicity only after choosing their common truncation.
-/

noncomputable section
open Finset Filter Real
open scoped Classical

namespace Intersective.Shifted

private theorem principal_sum (x : ℝ) :
    ∑ n ∈ Icc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n:ℂ) *
      (1 : DirichletCharacter ℂ 1) n = (Chebyshev.psi x : ℂ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Complex.ofReal_sum]
  apply sum_congr rfl
  intro n _
  have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
  rw [MulChar.one_apply hu, mul_one]

private def value (Z : Finset ℂ) (m : ℂ → ℕ) (x : ℝ) :=
  (Chebyshev.psi x : ℂ) - (x:ℂ) +
    ∑ z ∈ Z, (m z:ℂ) * (x:ℂ)^z / z

private theorem difference (Z : Finset ℂ) (m : ℂ → ℕ) (x : ℝ) :
    (Chebyshev.psi x : ℂ) - (x:ℂ) +
      ∑ z ∈ Z, (m z:ℂ) * (((x:ℂ)^z - (2:ℂ)^z) / z) =
    value Z m x - value Z m 2 + ((Chebyshev.psi 2:ℂ) - 2) := by
  simp only [value, Complex.ofReal_ofNat, sub_div, mul_sub, ← mul_div_assoc, sum_sub_distrib]
  abel

theorem principal_of_boxes (Z : ℝ → Finset ℂ) (m : ℂ → ℕ)
    (hz : ∀ (N : ℕ) z, z ∈ Z N → z.re = 1/2 ∧ |z.im| ≤ (N:ℝ))
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ (N j : ℕ),
      (∑ z ∈ Z N with ⌊|z.im|⌋₊ = j, (m z:ℝ)) ≤ C * log ((j:ℝ)+4))
    (he : ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → x ≤ T →
      ‖(Chebyshev.psi x : ℂ) - (x:ℂ) + ∑ z ∈ Z T, (m z:ℂ) * (x:ℂ)^z / z‖ ≤
        C * (log T)^2) : PrincipalExplicitInput := by
  obtain ⟨C,hC,hcount⟩ := hc
  obtain ⟨A,hA,hformula⟩ := he
  let b := (Chebyshev.psi 2:ℂ) - 2
  let D := ‖b‖ / (log 2)^2
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨3*C + (2*A + D),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4] with N hN
  have hN' : 2 ≤ (N:ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  obtain ⟨k,ρ,hρ,hlist⟩ := index_zeros (Z N) m (C := C) (q := 1)
    (hz N) (fun j => by simpa using hcount N j)
  refine ⟨k,ρ,hρ.1,?_,?_⟩
  · intro j
    exact (hρ.count hC.le le_rfl (by omega) hN j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (log_nonneg (by linarith)))
  intro x hx hxN
  rw [principal_sum, ite_eq_left rfl, hlist (fun z => ((x:ℂ)^z - (2:ℂ)^z) / z),
    difference]
  have hb : ‖b‖ ≤ D * (log N)^2 := by
    have hlog := log_pos (by norm_num : (1:ℝ) < 2)
    have hlog' := log_le_log (by norm_num) hN'
    exact (le_of_eq (div_mul_cancel₀ ‖b‖ (by positivity : (log 2)^2 ≠ 0)).symm).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le hlog' _) hD)
  have h₁ : ‖value (Z N) m x‖ ≤ A * (log N)^2 := hformula x N hx hN' hxN
  have h₂ : ‖value (Z N) m 2‖ ≤ A * (log N)^2 := hformula 2 N le_rfl hN' hN'
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) hb).trans ?_)
  linarith only [show 0 ≤ 3*C*(log N)^2 by positivity]

end Intersective.Shifted
