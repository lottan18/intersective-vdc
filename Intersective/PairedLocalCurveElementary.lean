module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Appendix F. Projection on a line and summing over components

The projection argument follows the line case of PaperLib's
`AlgebraicGeometry/LangWeilHypersurface/CurveExpSum.lean` (Apache-2.0),
modified to retain an arbitrary function of the first coordinate.
The overlap estimate adds one component at a time.
-/
open Finset Matrix
namespace Intersective.Curve

/-- If the second coordinate has nonzero coefficient, projection on the
first coordinate gives one point over every x. -/
public theorem sum_on_line {p : ℕ} [Fact p.Prime] (S : Finset (Fin 2 → ZMod p))
    (c a b : ZMod p) (hb : b ≠ 0) (hs : ∀ x, x ∈ S ↔ c + a * x 0 + b * x 1 = 0)
    (w : ZMod p → ℂ) : ∑ x ∈ S, w (x 0) = ∑ t, w t := by
  let y : ZMod p → ZMod p := fun t => -(c + a*t) * b⁻¹
  have hy (t) : b * y t = -(c + a*t) := by
    unfold y
    rw [mul_comm b,mul_assoc,inv_mul_cancel₀ hb,mul_one]
  refine sum_nbij' (fun x => x 0) (fun t => ![t,y t]) (fun _ _ => mem_univ _)
    (fun t _ => (hs _).mpr ?_) (fun x hx => ?_) (fun t _ => rfl) (fun _ _ => rfl)
  · change c + a*t + b*y t = 0
    rw [hy,add_neg_cancel]
  · have he := (hs x).mp hx
    ext i
    fin_cases i
    · rfl
    · change y (x 0) = x 1
      apply mul_left_cancel₀ hb
      rw [hy]
      exact (eq_neg_of_add_eq_zero_right he).symm

section
variable {ι α : Type*} [DecidableEq α]

private theorem card_inter_union_le (d : ι → ℕ) (V : ι → Finset α)
    (i : ι) (G : Finset ι)
    (h : ∀ j ∈ G, (V i ∩ V j).card ≤ d i * d j) :
    (V i ∩ G.biUnion V).card ≤ d i * ∑ j ∈ G, d j := by
  have he : V i ∩ G.biUnion V = G.biUnion (fun j => V i ∩ V j) := by
    ext x
    simp only [mem_inter,mem_biUnion]
    grind
  rw [he,mul_sum]
  exact card_biUnion_le.trans (sum_le_sum h)

private theorem norm_sum_union (s t : Finset α) (w : α → ℂ) (hw : ∀ x, ‖w x‖ = 1) :
    ‖∑ x ∈ s ∪ t, w x‖ ≤ ‖∑ x ∈ s, w x‖ + ‖∑ x ∈ t, w x‖ + (s ∩ t).card := by
  have he : (∑ x ∈ s ∪ t, w x) =
      (∑ x ∈ s, w x) + (∑ x ∈ t, w x) - ∑ x ∈ s ∩ t, w x :=
    eq_sub_of_add_eq sum_union_inter
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
  simpa [hw] using (norm_sum_le (s ∩ t) w)

/-- For pairwise intersections of size ≤ dᵢ dⱼ the total correction
is bounded by half the square of the sum of the degrees. -/
public theorem norm_sum_components_le (G : Finset ι) (d : ι → ℕ) (V : ι → Finset α)
    (w : α → ℂ) (hw : ∀ x, ‖w x‖ = 1) (A : ℝ)
    (hcomp : ∀ i ∈ G, ‖∑ x ∈ V i, w x‖ ≤ A * d i)
    (hinter : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → (V i ∩ V j).card ≤ d i * d j) :
    ‖∑ x ∈ G.biUnion V, w x‖ ≤ A * (∑ i ∈ G, (d i:ℝ)) + (∑ i ∈ G, (d i:ℝ))^2 / 2 := by
  classical
  induction G using Finset.induction with
  | empty => simp
  | @insert i G hi ih =>
    have hG : ∀ j ∈ G, j ∈ insert i G := fun _ hj => mem_insert_of_mem hj
    have hi' : i ∈ insert i G := mem_insert_self _ _
    have hcard : ((V i ∩ G.biUnion V).card : ℝ) ≤ (d i:ℝ) * ∑ j ∈ G, (d j:ℝ) := by
      have hle := card_inter_union_le d V i G fun j hj =>
        hinter i hi' j (hG j hj) (by rintro rfl; contradiction)
      exact_mod_cast hle
    have hnorm := ih (fun j hj => hcomp j (hG j hj))
      (fun j hj l hl => hinter j (hG j hj) l (hG l hl))
    rw [biUnion_insert,sum_insert hi]
    refine (norm_sum_union _ _ w hw).trans ((add_le_add
      (add_le_add (hcomp i hi') hnorm) hcard).trans ?_)
    nlinarith [sq_nonneg (d i:ℝ)]

end
end Intersective.Curve
