import Intersective.Pairs
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Finite.Basic

/-! # Appendix E. Selecting and descending the distinguished factor -/

open MvPolynomial
noncomputable section
namespace Intersective
namespace PairDescent

variable {p : ℕ} [Fact p.Prime]
abbrev E (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)
abbrev inc (p : ℕ) [Fact p.Prime] := algebraMap (ZMod p) (E p)
abbrev F (p : ℕ) [Fact p.Prime] := frobenius (E p) p

lemma fixed (x : ZMod p) : F p (inc p x) = inc p x := by
  exact DFunLike.congr_fun (Subsingleton.elim ((F p).comp (inc p)) (inc p)) x

lemma descend {g : PlanePoly (E p)} (hg : MvPolynomial.map (F p) g = g) :
    ∃ f : PlanePoly (ZMod p), MvPolynomial.map (inc p) f = g := by
  classical
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc
  have hc := congrArg (fun z : PlanePoly (E p) => z.coeff m) hg
  rw [coeff_map, F, frobenius_def] at hc
  have hb := (Subfield.mem_bot_iff_pow_eq_self (E p) p).mpr hc
  rw [← ZMod.fieldRange_castHom_eq_bot p, RingHom.mem_fieldRange] at hb
  rwa [show inc p = ZMod.castHom (m := p) dvd_rfl (E p) from Subsingleton.elim _ _]

lemma marked_factor {K : Type} [Field K] (χ : PlanePoly K →*₀ K)
    (H : PlanePoly K) (hn : H ≠ 0) (hz : χ H = 0) :
    ∃ g, Irreducible g ∧ g ∣ H ∧ χ g = 0 := by
  induction H using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hn rfl).elim
  | unit u hu => exact ((hu.map χ).ne_zero hz).elim
  | mul a i ha hi ih =>
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h|h
    · exact ⟨i, hi, dvd_mul_right _ _, h⟩
    · obtain ⟨g,hg,hga,hz⟩ := ih ha h
      exact ⟨g, hg, dvd_mul_of_dvd_right hga _, hz⟩

private lemma normalized_factor {K : Type} [Field K] (χ : PlanePoly K →*₀ K)
    (H : PlanePoly K) (hn : H ≠ 0) (hz : χ H = 0) :
    ∃ g u, Irreducible g ∧ H = g * u ∧ χ g = 0 ∧ ∃ m, g.coeff m = 1 := by
  obtain ⟨g, hg, ⟨u, he⟩, hz⟩ := marked_factor χ H hn hz
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hg.ne_zero
  have hu : IsUnit (C (g.coeff m)⁻¹ : PlanePoly K) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hm)).map C
  refine ⟨g * C (g.coeff m)⁻¹, C (g.coeff m) * u, (irreducible_mul_isUnit hu).mpr hg,
    ?_, by rw [map_mul, hz, zero_mul], m, ?_⟩
  · rw [he, mul_assoc, ← mul_assoc (C _), ← map_mul, inv_mul_cancel₀ hm, map_one, one_mul]
  · rw [mul_comm, coeff_C_mul, inv_mul_cancel₀ hm]

private lemma fixed_of_dvd {g : PlanePoly (E p)}
    (hn : g ≠ 0) (hd : g ∣ MvPolynomial.map (F p) g) {m} (hm : g.coeff m = 1) :
    MvPolynomial.map (F p) g = g := by
  have hdeg := totalDegree_le_of_support_subset (support_map_subset (F p) g)
  have hne : MvPolynomial.map (F p) g ≠ 0 :=
    (map_ne_zero_iff _ (map_injective (F p) (F p).injective)).mpr hn
  obtain ⟨u, hu⟩ := hd
  rw [hu] at hne hdeg
  rw [totalDegree_mul_of_isDomain hn (right_ne_zero_of_mul hne)] at hdeg
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show u.totalDegree = 0 by omega)
  rw [hc, mul_comm] at hu
  have ha := congrArg (fun z : PlanePoly (E p) => z.coeff m) hu
  rw [coeff_map, coeff_C_mul, hm, map_one, mul_one] at ha
  rw [hu, ← ha, map_one, one_mul]

/-- A multiplicative initial coefficient whose evaluation at one has a
simple zero distinguishes an absolutely irreducible component. -/
theorem component (H : PlanePoly (ZMod p))
    (w : PlanePoly (E p) →*₀ Polynomial (E p))
    (hF : ∀ g, w (MvPolynomial.map (F p) g) = Polynomial.map (F p) (w g))
    (hz : (w (MvPolynomial.map (inc p) H)).eval 1 = 0)
    (hs : (w (MvPolynomial.map (inc p) H)).derivative.eval 1 ≠ 0) :
    HasAbsoluteComponent H := by
  let χ := (Polynomial.evalRingHom (1 : E p)).toMonoidWithZeroHom.comp w
  have hn : MvPolynomial.map (inc p) H ≠ 0 := by
    intro he
    simp [he] at hs
  obtain ⟨g,u,hi,he,hg,m,hm⟩ := normalized_factor χ _ hn hz
  change (w g).eval 1 = 0 at hg
  have hu : (w u).eval 1 ≠ 0 := by
    rw [he, map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, hg, zero_mul, add_zero] at hs
    exact right_ne_zero_of_mul hs
  have hfu : (w (MvPolynomial.map (F p) u)).eval 1 ≠ 0 := by
    rw [hF]
    have ht := Polynomial.eval_map_apply (p := w u) (F p) 1
    rw [map_one] at ht
    rw [ht]
    exact (map_ne_zero_iff _ (F p).injective).mpr hu
  have he' := congrArg (MvPolynomial.map (F p)) he
  rw [MvPolynomial.map_map, show (F p).comp (inc p) = inc p from Subsingleton.elim _ _,
    map_mul, he] at he'
  have hd : g ∣ MvPolynomial.map (F p) g := by
    rcases hi.prime.dvd_or_dvd (he' ▸ dvd_mul_right g u :
        g ∣ MvPolynomial.map (F p) g * MvPolynomial.map (F p) u) with h|h
    · exact h
    · obtain ⟨v,hv⟩ := h
      exact (hfu (by rw [hv, map_mul, Polynomial.eval_mul, hg, zero_mul])).elim
  have hfix := fixed_of_dvd hi.ne_zero hd hm
  rw [hfix] at he'
  have hfix' := (mul_left_cancel₀ hi.ne_zero he').symm
  obtain ⟨G,hG⟩ := descend hfix
  obtain ⟨U,hU⟩ := descend hfix'
  refine ⟨G, by unfold absolutelyIrreducible; rwa [hG], U, ?_⟩
  apply map_injective (inc p) (inc p).injective
  rw [he, map_mul, hG, hU]

end PairDescent
end Intersective
