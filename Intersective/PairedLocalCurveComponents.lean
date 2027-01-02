module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier
import all PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveExpSum
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.NumberTheory.ExponentialSum.PolynomialWeilBound
import Intersective.PairedLocalCurveElementary
import Mathlib.Tactic

/-!
# Appendix E. Components of the curve with a polynomial phase

Adapted from PaperLib, AlgebraicGeometry/LangWeilHypersurface/CurveExpSum.lean
(Apache-2.0). The factorization and nonabsolute component bounds are used
directly. The changes here allow a polynomial in the first coordinate in
the phase, handle lines by the polynomial Weil bound, and sum errors
proportional to k times the degree of each component.
-/
open Finset Matrix
namespace MvPolynomial

variable {p k : ℕ} [hp : Fact p.Prime]

private theorem line_phase_bound {f : MvPolynomial (Fin 2) (ZMod p)}
    (hf : f.totalDegree = 1) (hv : ∀ x : ZMod p, ∃ y : ZMod p, eval ![x,y] f ≠ 0)
    (H : Polynomial (ZMod p)) (hpos : 1 ≤ H.natDegree) (hdeg : H.natDegree < p) :
    ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f, ZMod.stdAddChar (H.eval (x 0))‖ ≤
      ((H.natDegree : ℝ) - 1) * Real.sqrt p := by
  let c := f.coeff 0
  let a := f.coeff (Finsupp.single 0 1)
  let b := f.coeff (Finsupp.single 1 1)
  have he (x : Fin 2 → ZMod p) : eval x f = c + a*x 0 + b*x 1 := by
    rw [eval_eq_of_totalDegree_le_one hf.le, Fin.sum_univ_two, ← add_assoc]
  have hb : b ≠ 0 := by
    intro hb
    have ha : a ≠ 0 := by
      obtain ⟨i,hi⟩ := exists_coeff_single_one_ne_zero_of_totalDegree_eq_one hf
      fin_cases i
      · exact hi
      · exact (hi hb).elim
    obtain ⟨y,hy⟩ := hv (-(a⁻¹*c))
    apply hy
    rw [he]
    change c + a * -(a⁻¹*c) + b*y = 0
    rw [hb,zero_mul,add_zero,mul_neg,mul_inv_cancel_left₀ ha,add_neg_cancel]
  have hs (x) : x ∈ affineHypersurfaceZeroFinset (ZMod p) f ↔ c + a*x 0 + b*x 1 = 0 := by
    rw [mem_affineHypersurfaceZeroFinset_iff,he]
  rw [Intersective.Curve.sum_on_line _ c a b hb hs (fun t => ZMod.stdAddChar (H.eval t))]
  have hψ : (ZMod.stdAddChar (N := p)) ≠ 1 := by
    intro heq
    apply (one_ne_zero : (1:ZMod p) ≠ 0)
    apply ZMod.injective_stdAddChar
    rw [heq]
    rfl
  simpa only [ZMod.card] using ExponentialSum.norm_sum_addChar_poly_le_of_lt p hψ hpos hdeg

private theorem component_intersection {f g : MvPolynomial (Fin 2) (ZMod p)}
    (hrel : _root_.IsRelPrime f g) :
    (affineHypersurfaceZeroFinset (ZMod p) f ∩
      affineHypersurfaceZeroFinset (ZMod p) g).card ≤ f.totalDegree * g.totalDegree := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine le_trans (le_of_eq ?_) (IsRelPrime.natCard_commonAffineZeros_le (ZMod p) hrel)
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  simp [aeval_eq_eval]

private theorem nonabsolute_phase_bound {g : MvPolynomial (Fin 2) (ZMod p)}
    (hirr : Irreducible g) (hnot : ¬ g.IsAbsolutelyIrreducible) (hg : g.totalDegree ≤ k)
    (H : Polynomial (ZMod p)) :
    ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) g, ZMod.stdAddChar (H.eval (x 0))‖ ≤
      (5/2:ℝ) * k * Real.sqrt p * g.totalDegree := by
  have hcard := affineHypersurfaceCard_le_sq_of_not_isAbsolutelyIrreducible hirr hnot
  rw [affineHypersurfaceCard_eq_card_zeroFinset] at hcard
  have hsqrt : 1 ≤ Real.sqrt (p:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.out.one_le)
  refine (norm_sum_le _ _).trans ?_
  simp only [AddChar.norm_apply, sum_const, nsmul_eq_mul, mul_one]
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_pow,sq]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hk := Nat.cast_le (α := ℝ) |>.mpr hg
  nlinarith [mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg (α := ℝ) k)]

/-- Sum the bounds on all irreducible components, including the correction
for coincident points. The absolute-component estimate is used only in
degree at least two. -/
public theorem curve_sum_of_phase {f : MvPolynomial (Fin 2) (ZMod p)}
    (hphase : ∀ {g : MvPolynomial (Fin 2) (ZMod p)}, g.IsAbsolutelyIrreducible →
      2 ≤ g.totalDegree → g.totalDegree ≤ k → 4*k^2 < p →
      ∀ H : Polynomial (ZMod p), 1 ≤ H.natDegree → H.natDegree ≤ k →
      ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) g, ZMod.stdAddChar (H.eval (x 0))‖ ≤
        (5/2:ℝ) * k * g.totalDegree * Real.sqrt p)
    (hlarge : 4*k^2 < p) (hf : f ≠ 0) (hk : f.totalDegree ≤ k)
    (hv : ∀ x : ZMod p, ∃ y : ZMod p, eval ![x,y] f ≠ 0)
    (H : Polynomial (ZMod p)) (hpos : 1 ≤ H.natDegree) (hdeg : H.natDegree ≤ k) :
    ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f, ZMod.stdAddChar (H.eval (x 0))‖ ≤
      3 * (k:ℝ)^2 * Real.sqrt p := by
  classical
  obtain ⟨G,hirr,hrel,hdegree,hev⟩ := exists_finset_irreducible_factors f hf
  let V := fun g : MvPolynomial (Fin 2) (ZMod p) => affineHypersurfaceZeroFinset (ZMod p) g
  let w := fun x : Fin 2 → ZMod p => ZMod.stdAddChar (H.eval (x 0))
  have hV : affineHypersurfaceZeroFinset (ZMod p) f = G.biUnion V := by
    ext x
    simp only [V,mem_affineHypersurfaceZeroFinset_iff,mem_biUnion]
    exact hev x
  have hsqrt : 1 ≤ Real.sqrt (p:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.out.one_le)
  let A := (5/2:ℝ) * k * Real.sqrt p
  have hcomp (g) (hg : g ∈ G) : ‖∑ x ∈ V g, w x‖ ≤ A * g.totalDegree := by
    obtain ⟨hgi,hgd⟩ := hirr g hg
    have hgle : g.totalDegree ≤ k :=
      (single_le_sum (f := totalDegree) (fun _ _ => Nat.zero_le _) hg).trans (hdegree.trans hk)
    have hpos' : 1 ≤ g.totalDegree := by
      by_contra hlt
      have hgC : g = C (g.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
      have hc : g.coeff 0 ≠ 0 := fun h0 => hgi.ne_zero (by rw [hgC,h0,map_zero])
      exact hgi.not_isUnit (hgC ▸ hc.isUnit.map C)
    rcases eq_or_lt_of_le hpos' with hg1|hg2
    · have hv' (x : ZMod p) : ∃ y : ZMod p, eval ![x,y] g ≠ 0 := by
        obtain ⟨y,hy⟩ := hv x
        refine ⟨y, fun hy' => hy ?_⟩
        obtain ⟨u,hu⟩ := hgd
        rw [hu,map_mul,hy',zero_mul]
      have hkp : k < p := by nlinarith
      refine (line_phase_bound hg1.symm hv' H hpos (hdeg.trans_lt hkp)).trans ?_
      rw [← hg1,Nat.cast_one,mul_one]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Nat.cast_le (α := ℝ) |>.mpr hdeg,Nat.cast_nonneg (α := ℝ) k])
        (Real.sqrt_nonneg _)
    by_cases habs : g.IsAbsolutelyIrreducible
    · exact (hphase habs hg2 hgle hlarge H hpos hdeg).trans (le_of_eq (by unfold A; ring))
    · exact nonabsolute_phase_bound hgi habs hgle H
  rw [hV]
  refine (Intersective.Curve.norm_sum_components_le G totalDegree V w
    (fun _ => AddChar.norm_apply _ _) A hcomp
    (fun i hi j hj hne => component_intersection (hrel i hi j hj hne))).trans ?_
  have hd : ∑ g ∈ G, (g.totalDegree:ℝ) ≤ (k:ℝ) := by exact_mod_cast hdegree.trans hk
  have hA : 0 ≤ A := by unfold A; positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left hd hA)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 2) (by norm_num))).trans ?_
  unfold A
  nlinarith [mul_le_mul_of_nonneg_left hsqrt (sq_nonneg (k:ℝ))]

end MvPolynomial
