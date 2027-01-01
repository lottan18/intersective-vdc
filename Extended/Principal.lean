import Extended.PrincipalFormula
import Intersective.PrimePrincipal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH

/-! # The principal character input under GRH

The same zeros of ζ, each repeated according to its multiplicity, work at
all endpoints up to N. We apply RH to place the zeros on the critical line.
-/

noncomputable section
open RiemannZeta Finset
open scoped Classical

namespace Intersective.Shifted

theorem principal_explicit_of_rh (hrh : RiemannHypothesis) : PrincipalExplicitInput := by
  apply principal_of_boxes (zetaZerosInBox 0) zetaZeroOrder
  · intro N z hz
    have h := mem_zetaZerosInBox.mp hz
    exact ⟨TauCeti.riemannHypothesis_iff_mem_Ioo.mp hrh z h.1
      (re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hz), h.2.2.2⟩
  · apply principal_bands _ _ (fun z => riemannZeta z = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1)
    · intro T z
      simp only [mem_zetaZerosInBox, and_assoc]
    · exact exists_zetaZeroCount_unit_strip_le
  · exact exists_psi_explicit_formula_high

theorem principal_explicit_of_grh (h : TauCeti.GRH) : PrincipalExplicitInput :=
  principal_explicit_of_rh h.riemannHypothesis

end Intersective.Shifted
