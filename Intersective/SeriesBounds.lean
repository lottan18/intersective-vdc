import Intersective.SeriesComponent

/-!
# Appendices E and F. Bounds for the pair average in Case 4

The point count gives at least p/2 admissible pairs after increasing X₀
in terms of k. We give the deduction both from the normalized estimate (F.1)
and directly from the statement of Lemma F.1, including the positive degree
hypotheses on both polynomials.
-/

noncomputable section
open Finset Polynomial Real
namespace Intersective

/-- Chalk–Smith as in Lemma F.1, with d₁ and d₂ both positive. -/
def ChalkSmithEstimate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ψ f : PlanePoly (ZMod p)),
    0 < ψ.totalDegree → 0 < f.totalDegree →
    (∀ b : ZMod p, ∀ G : PlanePoly (ZMod p), absolutelyIrreducible G → G ∣ ψ →
      ¬ G ∣ f - MvPolynomial.C b) →
    let d₁ := (ψ.totalDegree : ℝ)
    let d₂ := (f.totalDegree : ℝ)
    ‖∑ z ∈ onCurve ψ, ZMod.stdAddChar (planeEval f z)‖ ≤
      (d₁ ^ 2 - 3*d₁ + 2*d₁*d₂) * √p + d₁ ^ 2

section
variable {p : ℕ} [hp : Fact p.Prime] {h : (ZMod p)[X]} {k : ℕ}

lemma coord_derivative_ne_zero (hd : h.derivative ≠ 0) : coordPoly 0 h.derivative ≠ 0 := by
  intro he
  have hz := congrArg (MvPolynomial.aeval (fun _ : Fin 2 => (X : (ZMod p)[X]))) he
  rw [coordPoly, ← aeval_algHom_apply, MvPolynomial.aeval_X, aeval_X_left_apply, map_zero] at hz
  exact hd hz

lemma pairCurve_degree_pos (hd : h.derivative ≠ 0) : 0 < (pairCurve h).totalDegree := by
  by_contra! hle
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hle)
  have hh := SeriesDescent.pderiv_curve h
  rw [he, MvPolynomial.pderiv_C] at hh
  exact coord_derivative_ne_zero hd hh.symm

lemma pairPhase_degree_pos (hd : h.derivative ≠ 0) {a : ZMod p} (ha : a ≠ 0) :
    0 < (pairPhase h a).totalDegree := by
  by_contra! hle
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hle)
  have hh := congrArg (MvPolynomial.pderiv 0) he
  rw [pairPhase, MvPolynomial.pderiv_C_mul, SeriesDescent.pderiv_coord,
    MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.pderiv_C] at hh
  exact mul_ne_zero ((map_ne_zero_iff _ (MvPolynomial.C_injective (Fin 2) (ZMod p))).mpr ha)
    (coord_derivative_ne_zero hd) hh

/-- Apply Lemma F.1 to h(X)+h(Y) with the phase a h(X). -/
theorem allPairs_bound_of_estimate (bombieri : ChalkSmithEstimate) (hd : h.derivative ≠ 0)
    (hk : h.natDegree ≤ k) {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ z ∈ allPairs h, ZMod.stdAddChar (a * h.eval z.1)‖ ≤
      3 * (k : ℝ)^2 * √p + (k : ℝ)^2 := by
  have hb := bombieri p _ _ (pairCurve_degree_pos hd) (pairPhase_degree_pos hd ha)
    (pairPhase_nonconstant hd ha)
  simp only [onCurve_pairCurve, planeEval_pairPhase] at hb
  have h₁ : ((pairCurve h).totalDegree : ℝ) ≤ k :=
    Nat.cast_le.mpr ((pairCurve_degree h).trans hk)
  have h₂ : ((pairPhase h a).totalDegree : ℝ) ≤ k :=
    Nat.cast_le.mpr ((pairPhase_degree h a).trans hk)
  apply hb.trans
  have hsq := pow_le_pow_left₀ (by positivity) h₁ 2
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) hsq
  have hm := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) (pairCurve h).totalDegree]

/-- Equation (F.1) after removing the pairs with a critical coordinate. -/
theorem pairAverage_bound_of_estimate (bombieri : ChalkSmithEstimate) (hd : h.derivative ≠ 0)
    (hk : h.natDegree ≤ k) {a : ZMod p} (ha : a ≠ 0) :
    ‖pairAverage h a‖ ≤ 6 * (k : ℝ)^2 * √p / (pairSet h).card := by
  rw [pairAverage, norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let f := fun z : ZMod p × ZMod p => ZMod.stdAddChar (a * h.eval z.1)
  have he : ‖∑ z ∈ allPairs h \ pairSet h, f z‖ ≤ 2 * (k : ℝ)^2 := by
    refine (norm_sum_le _ _).trans ?_
    simpa [f, AddChar.norm_apply] using excluded_pairs_real hd hk
  have htot := allPairs_bound_of_estimate bombieri hd hk ha
  have hsqrt : 1 ≤ √(p : ℝ) := one_le_sqrt.mpr (by exact_mod_cast hp.out.one_le)
  change ‖∑ z ∈ pairSet h, f z‖ ≤ _
  have hsum := sum_sdiff (f := f) (pairSet_subset h)
  rw [show (∑ z ∈ pairSet h, f z) =
      (∑ z ∈ allPairs h, f z) - ∑ z ∈ allPairs h \ pairSet h, f z by
      rw [← hsum, add_sub_cancel_left]]
  apply (norm_sub_le _ _).trans
  apply (add_le_add htot he).trans
  linarith only [mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 * (k : ℝ)^2)]

end

/-- Appendix E. The count is uniform over all the admissible primes. -/
theorem case_four_count (schmidt : SchmidtBound) (k : ℕ) :
    ∃ X₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (h : ℤ[X]),
      X₀ < p → h.natDegree ≤ k → h.natDegree < p → SymmetricAt h p → GoodReduction h p →
      let H := h.map (algebraMap ℤ (ZMod p))
      H.derivative ≠ 0 ∧ (p : ℝ) / 2 ≤ (pairSet H).card := by
  obtain ⟨A,hA,hcount⟩ := pair_count_lower schmidt k
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*A)^2)
  refine ⟨N,?_⟩
  intro p hp h hNp hk hlt hs hg H
  obtain ⟨hd,hc⟩ := hs.component hg hlt
  refine ⟨hd,le_trans ?_ (hcount p H (natDegree_map_le.trans hk) hd hc)⟩
  have hpos : 0 ≤ (p : ℝ) := by positivity
  have hle : 2*A ≤ √(p : ℝ) := by
    rw [le_sqrt (by positivity) hpos]
    exact (hN.trans (Nat.cast_lt.mpr hNp)).le
  nlinarith only [mul_le_mul_of_nonneg_right hle (sqrt_nonneg p),sq_sqrt hpos]

/-- Case 4 follows on inserting the normalized estimate from Appendix F. -/
theorem case_four_of_average (schmidt : SchmidtBound) (k : ℕ)
    (hAvg : ∀ (p : ℕ) [Fact p.Prime] (h : (ZMod p)[X]),
      4*k^2 < p → h.derivative ≠ 0 → h.natDegree ≤ k →
      ∀ a : ZMod p, a ≠ 0 → ‖pairAverage h a‖ ≤ 6 * (k : ℝ)^2 * √p / (pairSet h).card) :
    ∃ X₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (h : ℤ[X]),
      X₀ < p → h.natDegree ≤ k → h.natDegree < p → SymmetricAt h p → GoodReduction h p →
      let H := h.map (algebraMap ℤ (ZMod p))
      (pairSet H).Nonempty ∧ ∀ a : ZMod p, a ≠ 0 →
        ‖pairAverage H a‖ ≤ 12 * (k : ℝ)^2 / √p := by
  obtain ⟨N,hN⟩ := case_four_count schmidt k
  refine ⟨max N (4*k^2),?_⟩
  intro p hp h hNp hk hlt hs hg H
  obtain ⟨hNp,hkp⟩ := max_lt_iff.mp hNp
  obtain ⟨hd,hc⟩ := hN p h hNp hk hlt hs hg
  have hpp : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hcp : 0 < ((pairSet H).card : ℝ) := lt_of_lt_of_le (by positivity) hc
  refine ⟨card_pos.mp (Nat.cast_pos.mp hcp),?_⟩
  intro a ha
  apply (hAvg p H hkp hd (natDegree_map_le.trans hk) a ha).trans
  rw [div_le_div_iff₀ hcp (sqrt_pos.mpr hpp), mul_assoc, ← sq, sq_sqrt hpp.le]
  linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 12 * (k : ℝ)^2)]

/-- Case 4 with precisely the hypotheses of the two quoted estimates. -/
theorem case_four_bounds (schmidt : SchmidtBound) (bombieri : ChalkSmithEstimate) (k : ℕ) :
    ∃ X₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (h : ℤ[X]),
      X₀ < p → h.natDegree ≤ k → h.natDegree < p → SymmetricAt h p → GoodReduction h p →
      let H := h.map (algebraMap ℤ (ZMod p))
      (pairSet H).Nonempty ∧ ∀ a : ZMod p, a ≠ 0 →
        ‖pairAverage H a‖ ≤ 12 * (k : ℝ)^2 / √p :=
  case_four_of_average schmidt k fun _ _ _ _ hd hk _ ha =>
    pairAverage_bound_of_estimate bombieri hd hk ha

/-- Compatibility with the earlier statement of the exponential sum input. -/
theorem case_four_bounds' (schmidt : SchmidtBound) (bombieri : ChalkSmithBound) (k : ℕ) :
    ∃ X₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (h : ℤ[X]),
      X₀ < p → h.natDegree ≤ k → h.natDegree < p → SymmetricAt h p → GoodReduction h p →
      let H := h.map (algebraMap ℤ (ZMod p))
      (pairSet H).Nonempty ∧ ∀ a : ZMod p, a ≠ 0 →
        ‖pairAverage H a‖ ≤ 12 * (k : ℝ)^2 / √p :=
  case_four_of_average schmidt k fun _ _ _ _ hd hk _ ha =>
    pairAverage_bound bombieri hd hk ha

end Intersective
