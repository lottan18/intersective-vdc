import Intersective.PairCurves

/-! # Passing between the product and function coordinates of the affine plane -/

open Finset
noncomputable section
namespace Intersective
variable {p : ℕ} [Fact p.Prime]

lemma onCurve_coordinates {A : Type*} [AddCommMonoid A] (G : PlanePoly (ZMod p))
    (f : ZMod p × ZMod p → A) :
    (∑ z ∈ onCurve G, f z) =
      ∑ v ∈ univ.filter (fun v : Fin 2 → ZMod p => MvPolynomial.eval v G = 0), f (v 0,v 1) := by
  have hid (v : Fin 2 → ZMod p) : ![v 0,v 1] = v := by
    funext i
    fin_cases i <;> rfl
  refine sum_bij' (fun z _ => ![z.1,z.2]) (fun v _ => (v 0,v 1)) ?_ ?_
    (fun _ _ => rfl) (fun v _ => hid v) (fun _ _ => rfl)
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa only [planeEval, MvPolynomial.aeval_eq_eval] using (mem_filter.mp hz).2
  · intro v hv
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa only [planeEval, MvPolynomial.aeval_eq_eval, hid] using (mem_filter.mp hv).2

end Intersective
