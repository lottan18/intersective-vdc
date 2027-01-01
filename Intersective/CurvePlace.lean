module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ArtinSchreierEuler
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.FieldTheory.FunctionField.Place.Basic
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
# Polynomial phases at places of a curve

A pole of x of order m becomes a pole of H(x) of order m deg H.
At a rational place where x is regular, evaluation of H commutes with
specialization. These are the local changes for the phase a h(X).
-/

open Polynomial
namespace TauCeti
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    (P : Place (ZMod p) K) {x : K} (H : Polynomial (ZMod p))

public theorem ord_phase (hne : H ≠ 0) (hx : P.ord x < 0) :
    P.ord (Polynomial.aeval x H) = (H.natDegree : ℤ) * P.ord x := by
  have hlt : 1 < P.valuation x := by
    by_contra! hx'
    exact hx.not_ge (P.mem_integers_iff_ord_nonneg.mp (P.mem_integers_iff.mpr hx'))
  rw [← P.ord_pow, P.ord_def, P.ord_def,
    Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hlt hne,
    map_pow]

public theorem phase_integral (hx : x ∈ P.integers) : Polynomial.aeval x H ∈ P.integers :=
  P.adjoin_le_integers_iff.mpr hx _ (Polynomial.aeval_mem_adjoin_singleton (ZMod p) x)

public theorem phase_trace (hd : P.degree = 1) (hx : x ∈ P.integers) :
    placeTraceEval P (Polynomial.aeval x H) = H.eval (placeTraceEval P x) := by
  let y : P.integers := ⟨x,hx⟩
  obtain ⟨c,hc⟩ := P.degree_eq_one_iff_algebraMap_surjective.mp hd
    (IsLocalRing.residue P.integers y)
  rw [placeTraceEval_eq_of_degree_eq_one hd hx c hc.symm]
  apply placeTraceEval_eq_of_degree_eq_one hd (phase_integral P H hx)
  have hcoe : (⟨aeval x H,phase_integral P H hx⟩ : P.integers) = aeval y H := by
    apply Subtype.ext
    exact (P.coe_aeval_integers H y).symm
  rw [hcoe, P.residue_aeval, ← hc, aeval_algebraMap_apply_eq_algebraMap_eval]

end TauCeti
