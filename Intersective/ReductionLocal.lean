import Intersective.ReductionDefs
import Mathlib.NumberTheory.Padics.Hensel

/-!
## Appendix G. Hensel lifts and unit Taylor coefficients

For a simple residue root the translated polynomial has the form
X times a polynomial with unit constant term. Raising the factor to
its original multiplicity and adjoining the other factors preserves
the unit property.
-/
open Polynomial
namespace Intersective
variable {p : ℕ} [Fact p.Prime]

theorem reduce_aeval (h : ℤ[X]) (z : ℤ_[p]) :
    PadicInt.toZMod (aeval z h) = aeval (PadicInt.toZMod z) h :=
  (aeval_algHom_apply PadicInt.toZMod.toIntAlgHom z h).symm

theorem reduction_zero_iff (z : ℤ_[p]) :
    PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem unit_of_reduction_ne_zero {z : ℤ_[p]} (hz : PadicInt.toZMod z ≠ 0) :
    IsUnit z := by
  by_contra hn
  exact hz ((reduction_zero_iff z).mpr (PadicInt.not_isUnit_iff.mp hn))

/-- Hensel lifting for a simple residue root. -/
theorem lift_simple_root {g : ℤ[X]} {x : ZMod p}
    (hx : aeval x g = 0) (hd : aeval x g.derivative ≠ 0) :
    ∃ z : ℤ_[p], PadicInt.toZMod z = x ∧ aeval z g = 0 := by
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective x
  let y : ℤ_[p] := a
  have hy : PadicInt.toZMod y = x := by simp [y, ha]
  have hg0 : ‖aeval y g‖ < 1 := by
    rw [← reduction_zero_iff, reduce_aeval, hy]
    exact hx
  have hgd : ‖aeval y g.derivative‖ = 1 := by
    apply PadicInt.isUnit_iff.mp
    apply unit_of_reduction_ne_zero
    rwa [reduce_aeval, hy]
  obtain ⟨z,hz,hzy,_,_⟩ := hensels_lemma (F := g) (a := y) (by simpa [hgd] using hg0)
  refine ⟨z,?_,hz⟩
  rw [hgd, ← reduction_zero_iff, map_sub, sub_eq_zero, hy] at hzy
  exact hzy

/-- Translation by a p-adic integer commutes with extending scalars. -/
theorem translated_aeval (g : ℤ[X]) (z : ℤ_[p]) :
    aeval (C z + X) g = (g.map (algebraMap ℤ ℤ_[p])).comp (C z + X) := by
  rw [comp_eq_aeval, aeval_map_algebraMap]

theorem translated_at_zero (g : ℤ[X]) (z : ℤ_[p]) :
    eval 0 (aeval (C z + X) g) = aeval z g := by
  rw [translated_aeval, eval_comp, eval_add, eval_C, eval_X, add_zero, eval_map_algebraMap]

theorem translated_derivative (g : ℤ[X]) (z : ℤ_[p]) :
    derivative (aeval (C z + X) g) = aeval (C z + X) g.derivative := by
  rw [translated_aeval, translated_aeval, derivative_comp, derivative_map]
  simp

/-- Extract the constant term of the polynomial left over after dividing
by X to the order of vanishing. -/
theorem unitExpansion_of_factor {g : ℤ[X]} {z : ℤ_[p]} {r : ℕ}
    (hr : 1 ≤ r) (hu : r ≤ g.natDegree) (A : ℤ_[p][X])
    (he : aeval (C z + X) g = X^r * A) (hA : IsUnit (eval 0 A)) :
    UnitExpansion g z := by
  obtain ⟨P,hP⟩ := X_dvd_sub_C (p := A)
  rw [coeff_zero_eq_eval_zero] at hP
  refine ⟨r,eval 0 A,P,hr,hu,hA,?_⟩
  rw [he, ← hP, add_sub_cancel]

theorem unitExpansion_of_simple_root {g : ℤ[X]} {z : ℤ_[p]}
    (hg : 0 < g.natDegree) (hz : aeval z g = 0)
    (hd : IsUnit (aeval z g.derivative)) : UnitExpansion g z := by
  have hv : X ∣ aeval (C z + X) g := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, translated_at_zero, hz]
  obtain ⟨A,hA⟩ := hv
  refine unitExpansion_of_factor (r := 1) le_rfl hg A (by rwa [pow_one]) ?_
  rw [← translated_at_zero, ← translated_derivative, hA, derivative_mul] at hd
  simpa using hd

/-- A polynomial with only simple residue roots has good reduction. -/
theorem goodReduction_of_simple {g : ℤ[X]} (hg : 0 < g.natDegree)
    (hs : ∀ x : ZMod p, aeval x g = 0 → aeval x g.derivative ≠ 0) :
    GoodReduction g p := by
  have he (z : ℤ_[p]) (hz : aeval z g = 0) : UnitExpansion g z := by
    apply unitExpansion_of_simple_root hg hz
    apply unit_of_reduction_ne_zero
    rw [reduce_aeval]
    exact hs _ (by rw [← reduce_aeval, hz, map_zero])
  refine ⟨?_,he⟩
  intro x hx
  obtain ⟨z,hzx,hz⟩ := lift_simple_root hx (hs x hx)
  exact ⟨z,hzx,hz,he z hz⟩

/-- A power multiplies the order of vanishing by the exponent. -/
theorem UnitExpansion.pow {g : ℤ[X]} {z : ℤ_[p]} (h : UnitExpansion g z)
    {m : ℕ} (hm : 0 < m) : UnitExpansion (g^m) z := by
  obtain ⟨r,c,P,hr,hu,hc,he⟩ := h
  refine unitExpansion_of_factor (r := m*r) (Nat.mul_pos hm hr)
    (by rw [natDegree_pow]; exact Nat.mul_le_mul_left m hu) ((C c + X*P)^m) ?_ ?_
  · rw [map_pow, he, mul_pow, Nat.mul_comm m r, pow_mul]
  · simpa using hc.pow m

/-- Adjoining a factor that is a unit at z preserves the order of vanishing. -/
theorem UnitExpansion.mul {f g : ℤ[X]} {z : ℤ_[p]} (h : UnitExpansion f z)
    (hu : IsUnit (aeval z g)) : UnitExpansion (f*g) z := by
  obtain ⟨r,c,P,hr,hrf,hc,he⟩ := h
  have hf : f ≠ 0 := by intro h0; rw [h0,natDegree_zero] at hrf; omega
  have hg : g ≠ 0 := by intro h0; exact hu.ne_zero (by rw [h0,map_zero])
  refine unitExpansion_of_factor hr (by rw [natDegree_mul hf hg]; omega)
    ((C c + X*P) * aeval (C z + X) g) ?_ ?_
  · rw [map_mul, he, mul_assoc]
  · rw [eval_mul, translated_at_zero]
    simpa using hc.mul hu

theorem GoodReduction.pow {g : ℤ[X]} (h : GoodReduction g p) {m : ℕ} (hm : 0 < m) :
    GoodReduction (g^m) p := by
  constructor
  · intro x hx
    rw [map_pow, pow_eq_zero_iff hm.ne'] at hx
    obtain ⟨z,hzx,hz,he⟩ := h.lift x hx
    exact ⟨z,hzx,by rw [map_pow,hz,zero_pow hm.ne'],he.pow hm⟩
  · intro z hz
    rw [map_pow, pow_eq_zero_iff hm.ne'] at hz
    exact (h.expand z hz).pow hm

/-- Disjoint residue root sets ensure that at each root only one factor
vanishes and all the others are units. -/
theorem GoodReduction.mul {f g : ℤ[X]} (hf : GoodReduction f p) (hg : GoodReduction g p)
    (hd : ∀ x : ZMod p, aeval x f = 0 → aeval x g ≠ 0) : GoodReduction (f*g) p := by
  have he (z : ℤ_[p]) (hz : aeval z (f*g) = 0) : UnitExpansion (f*g) z := by
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with hz|hz
    · apply (hf.expand z hz).mul
      apply unit_of_reduction_ne_zero
      rw [reduce_aeval]
      exact hd _ (by rw [← reduce_aeval, hz, map_zero])
    · rw [mul_comm]
      apply (hg.expand z hz).mul
      apply unit_of_reduction_ne_zero
      rw [reduce_aeval]
      exact fun h0 => hd _ h0 (by rw [← reduce_aeval, hz, map_zero])
  refine ⟨?_,he⟩
  intro x hx
  rw [map_mul, mul_eq_zero] at hx
  rcases hx with hx|hx
  · obtain ⟨z,hzx,hz,_⟩ := hf.lift x hx
    have hz' : aeval z (f*g) = 0 := by rw [map_mul, hz, zero_mul]
    exact ⟨z,hzx,hz',he z hz'⟩
  · obtain ⟨z,hzx,hz,_⟩ := hg.lift x hx
    have hz' : aeval z (f*g) = 0 := by rw [map_mul, hz, mul_zero]
    exact ⟨z,hzx,hz',he z hz'⟩

end Intersective
