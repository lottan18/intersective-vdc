import Intersective.ProgressionArcs
import Intersective.CircleMinimum

/-! # Proposition 5.3 with arbitrary weights

The maximum is attained at a reduced fraction in the major arcs.
The constant added to the polynomial is the least allowable E.
-/
noncomputable section
open Real Polynomial Filter Finset
namespace Intersective.SectionFive

theorem pointwise {S : Finset (ℕ × ℕ)} {C : ℕ × ℕ → ℂ} {A E P₀ Pθ : ℝ}
    (hq : ∀ i ∈ S, 0 < i.2) (hA : 0 < A) (h0 : 0 < P₀)
    (hθ : PowerArc S C A E P₀ Pθ) {i : ℕ × ℕ}
    (hmax : ∀ j ∈ S, sectorError (C j) j.2 ≤ sectorError (C i) i.2) :
    -(A * (sectorError (C i) i.2 + E) * P₀) ≤ Pθ := by
  have hi0 : 0 ≤ sectorError (C i) i.2 := div_nonneg Metric.infDist_nonneg (by positivity)
  rcases hθ with hm | ⟨j,hj,J,hmain,hJ,harg⟩
  · linarith [mul_nonneg (mul_nonneg hA.le hi0) h0.le]
  have hu : Metric.infDist (C j) quarterSector / j.2 * ‖J‖ ≤
      sectorError (C i) i.2 * (A * P₀) :=
    mul_le_mul (hmax j hj) hJ (norm_nonneg _) hi0
  have hv := div_le_div_of_nonneg_right (sector_product_lower (C := C j) harg)
    (show (0 : ℝ) < j.2 from Nat.cast_pos.mpr (hq j hj)).le
  rw [neg_div, mul_div_right_comm] at hv
  linarith

/-- The same weights occur in the trigonometric polynomial P and
the complete sum C. The step bound M is fixed before N. -/
theorem proposition_5_3 {h : ℤ[X]} {M : ℕ} (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) (hM : 0 < M) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      let X := quasiX h N
      let H := quasiH h.natDegree X (log N)
      let V := quasiV h.natDegree X
      let S := majorIndices ((h.leadingCoeff:ℝ) * X^(2/3:ℝ))
      ∀ (F : Family) (w : ℕ → ℝ), Bounded h.natDegree M V F → Weights V w →
        let P := fun θ => (BH h F n₀ V w X H θ).re
        let C := fun i : ℕ × ℕ => globalC h F ⌊V⌋₊ w i.1 i.2
        let err := fun i => sectorError (C i) i.2
        0 < P 0 ∧ ∃ i ∈ S, (∀ j ∈ S, err j ≤ err i) ∧
          ∃ (E : ℝ) (a : ℕ → ℝ),
            IsLeast {e : ℝ | 0 ≤ e ∧ ∀ x, -e ≤ P x} E ∧
            Witness (values h) N (E / (E + P 0)) a ∧
            (∀ θ, cosineSum (freqs (values h) N) id a (E / (E + P 0)) θ =
              (E + P θ) / (E + P 0)) ∧
            delta (values h) N ≤ E / (E + P 0) ∧
            E / (E + P 0) ≤ A * (err i + quasiErr h.natDegree X) := by
  obtain ⟨n₀,hn,A,hA,hs⟩ := arcs hk ha hM
  refine ⟨n₀,hn,A,hA,?_⟩
  filter_upwards [hs] with N hN
  intro X H V S F w hF hw P C err
  obtain ⟨_,hne,hq,hrows⟩ := hN
  obtain ⟨⟨b,hb⟩,h0,harc⟩ := hrows F w hF hw
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image err hne
  have hp : 0 < P 0 := h0
  refine ⟨hp,i,hi,hmax,?_⟩
  have he : cosineSum (freqs (values h) N) id b 0 = P := funext hb
  have hmin := witness_minimum (values h) N b (by rw [he]; exact hp)
  dsimp only at hmin
  rw [he] at hmin
  obtain ⟨E,hE,hW,hwit⟩ := hmin
  refine ⟨E,_,hE,hW,hwit,delta_le hW,?_⟩
  have hE0 := hE.1.1
  have herr : 0 ≤ err i := div_nonneg Metric.infDist_nonneg (by positivity)
  have hcost : 0 ≤ A * (err i + quasiErr h.natDegree X) := by
    have hx : 0 ≤ X := by unfold X quasiX; positivity
    unfold quasiErr
    positivity
  have ht : E ≤ A * (err i + quasiErr h.natDegree X) * P 0 :=
    hE.2 ⟨mul_nonneg hcost hp.le,fun θ => pointwise (C := C) (i := i) hq hA hp (harc θ) hmax⟩
  apply (div_le_iff₀ (add_pos_of_nonneg_of_pos hE0 hp)).mpr
  exact ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hE0) hcost)

end Intersective.SectionFive
