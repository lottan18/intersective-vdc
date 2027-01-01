import Intersective.PairCurves

/-! # Appendices D and E. Counting pairs and bounding their average

The external estimates are parameters. The first is the plane-curve
estimate of Schmidt as stated in Appendix E. The second is the explicit
Chalk–Smith estimate of Appendix F.
-/

open Finset Polynomial Real
noncomputable section
namespace Intersective

/-- Schmidt's estimate, uniform over absolutely irreducible plane curves
of bounded total degree. -/
def SchmidtBound : Prop :=
  ∀ k : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ (p : ℕ) [Fact p.Prime] (G : PlanePoly (ZMod p)),
    absolutelyIrreducible G → G.totalDegree ≤ k →
      |((onCurve G).card : ℝ) - p| ≤ A * √p

/-- Theorem 2 of Chalk–Smith with condition (C). -/
def ChalkSmithBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ψ f : PlanePoly (ZMod p)), ψ ≠ 0 →
    (∀ b : ZMod p, ∀ G : PlanePoly (ZMod p), absolutelyIrreducible G → G ∣ ψ →
      ¬ G ∣ f - MvPolynomial.C b) →
    let d₁ := (ψ.totalDegree : ℝ)
    let d₂ := (f.totalDegree : ℝ)
    ‖∑ z ∈ onCurve ψ, ZMod.stdAddChar (planeEval f z)‖ ≤
      (d₁ ^ 2 - 3*d₁ + 2*d₁*d₂) * √p + d₁ ^ 2

def HasAbsoluteComponent {K : Type} [Field K] (H : PlanePoly K) : Prop :=
  ∃ G : PlanePoly K, absolutelyIrreducible G ∧ G ∣ H

variable {p : ℕ} [hp : Fact p.Prime] {h : (ZMod p)[X]} {k : ℕ}

theorem onCurve_subset_of_dvd {G H : PlanePoly (ZMod p)} (hg : G ∣ H) :
    onCurve G ⊆ onCurve H := by
  obtain ⟨U, rfl⟩ := hg
  intro z hz
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have he := (mem_filter.mp hz).2
  unfold planeEval at *
  rw [map_mul, he, zero_mul]

theorem excluded_pairs_real (hd : h.derivative ≠ 0) (hk : h.natDegree ≤ k) :
    ((allPairs h \ pairSet h).card : ℝ) ≤ 2 * (k : ℝ)^2 := by
  have hle : (allPairs h \ pairSet h).card ≤ 2 * k ^ 2 := by
    refine (excluded_pairs_card hd).trans ?_
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) ((Nat.sub_le _ _).trans hk)
  exact_mod_cast hle

/-- The count before and after the removal of at most 2k(k−1) points. -/
theorem pair_count_lower (schmidt : SchmidtBound) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (p : ℕ) [Fact p.Prime] (h : (ZMod p)[X]),
      h.natDegree ≤ k → h.derivative ≠ 0 → HasAbsoluteComponent (pairCurve h) →
      (p : ℝ) - A * √p ≤ (pairSet h).card := by
  obtain ⟨A,hA,hs⟩ := schmidt k
  refine ⟨A + 2 * (k : ℝ)^2, by positivity, ?_⟩
  intro p hp h hk hd hcomp
  obtain ⟨G, hi, hg⟩ := hcomp
  have hdeg := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hg (pairCurve_ne_zero hd)
  have hG := (abs_le.mp (hs p G hi (hdeg.trans ((pairCurve_degree _).trans hk)))).1
  have hsub := card_le_card (onCurve_subset_of_dvd hg)
  rw [onCurve_pairCurve, ← card_sdiff_add_card_eq_card (pairSet_subset h)] at hsub
  have he : ((onCurve G).card : ℝ) ≤ (allPairs h \ pairSet h).card +
      ((pairSet h).card : ℝ) := by exact_mod_cast hsub
  have hsqrt : 1 ≤ √(p : ℝ) := one_le_sqrt.mpr (by exact_mod_cast hp.out.one_le)
  linarith only [hG, he, excluded_pairs_real hd hk,
    mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 * (k : ℝ)^2)]

/-- The full character sum on the curve, before excluding critical coordinates. -/
theorem allPairs_bound (bombieri : ChalkSmithBound) (hd : h.derivative ≠ 0)
    (hk : h.natDegree ≤ k) {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ z ∈ allPairs h, ZMod.stdAddChar (a * h.eval z.1)‖ ≤
      3 * (k : ℝ)^2 * √p + (k : ℝ)^2 := by
  have hb := bombieri p _ _ (pairCurve_ne_zero hd) (pairPhase_nonconstant hd ha)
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

/-- Appendix F. The explicit bound for the normalized sum. -/
theorem pairAverage_bound (bombieri : ChalkSmithBound) (hd : h.derivative ≠ 0)
    (hk : h.natDegree ≤ k) {a : ZMod p} (ha : a ≠ 0) :
    ‖pairAverage h a‖ ≤ 6 * (k : ℝ)^2 * √p / (pairSet h).card := by
  rw [pairAverage, norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let f := fun z : ZMod p × ZMod p => ZMod.stdAddChar (a * h.eval z.1)
  have he : ‖∑ z ∈ allPairs h \ pairSet h, f z‖ ≤ 2 * (k : ℝ)^2 := by
    refine (norm_sum_le _ _).trans ?_
    simpa [f, AddChar.norm_apply] using excluded_pairs_real hd hk
  have htot := allPairs_bound bombieri hd hk ha
  have hsqrt : 1 ≤ √(p : ℝ) := one_le_sqrt.mpr (by exact_mod_cast hp.out.one_le)
  change ‖∑ z ∈ pairSet h, f z‖ ≤ _
  have hsum := sum_sdiff (f := f) (pairSet_subset h)
  rw [show (∑ z ∈ pairSet h, f z) =
      (∑ z ∈ allPairs h, f z) - ∑ z ∈ allPairs h \ pairSet h, f z by
      rw [← hsum, add_sub_cancel_left]]
  apply (norm_sub_le _ _).trans
  apply (add_le_add htot he).trans
  linarith only [mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ (k : ℝ)^2)]

end Intersective
