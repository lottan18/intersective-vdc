import Intersective.Power
import Intersective.Quasi

/-! §§5 and 7. From pointwise major and minor arc estimates to the
circle criterion, followed by the sector and truncation estimates. -/
noncomputable section
open Filter Polynomial
namespace Intersective

def quarterSector : Set ℂ := {z : ℂ | |z.im| ≤ z.re}

def sectorError (z : ℂ) (q : ℕ) : ℝ := Metric.infDist z quarterSector / q

/-- The real part on a minor arc is bounded below by minus the error.
On a major arc the integral J has argument at most π/4 in absolute value.
Pairs in S store numerator and denominator in that order. -/
def PowerArc (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) (L E B₀ Bx : ℝ) : Prop :=
  -(L * E) * B₀ ≤ Bx ∨
    ∃ i ∈ S, ∃ J : ℂ, (C i * J).re / i.2 - L * E * B₀ ≤ Bx ∧
      ‖J‖ ≤ L * B₀ ∧ J ∈ quarterSector

/-- Replace C by its nearest point in the sector. -/
theorem sector_product_lower {C J : ℂ} (hJ : J ∈ quarterSector) :
    -(Metric.infDist C quarterSector * ‖J‖) ≤ (C*J).re := by
  have hclosed : IsClosed quarterSector :=
    isClosed_le Complex.continuous_im.abs Complex.continuous_re
  obtain ⟨z,hz,hd⟩ := hclosed.exists_infDist_eq_dist ⟨0,by simp [quarterSector]⟩ C
  change |z.im| ≤ z.re at hz
  change |J.im| ≤ J.re at hJ
  have hzJ : 0 ≤ (z*J).re := by
    rw [Complex.mul_re, sub_nonneg]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hz hJ (abs_nonneg _) ((abs_nonneg _).trans hz))
  have h := (neg_le_abs ((C-z)*J).re).trans (Complex.abs_re_le_norm _)
  rw [norm_mul, sub_mul, Complex.sub_re] at h
  rw [hd, dist_eq_norm]
  linarith

/-- Proposition (circle criterion), with the maximum taken over S. -/
theorem circle_criterion (F : Set ℤ) (N : ℕ) (b : ℕ → ℝ)
    (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → ℂ) (L E : ℝ)
    (hs : S.Nonempty) (hq : ∀ i ∈ S, 0 < i.2)
    (hL : 0 < L) (hE : 0 ≤ E)
    (hB : 0 < cosineSum (freqs F N) id b 0 0)
    (harc : ∀ x, PowerArc S C L E (cosineSum (freqs F N) id b 0 0)
      (cosineSum (freqs F N) id b 0 x)) :
    ∃ i ∈ S, delta F N ≤ L * (sectorError (C i) i.2 + E) := by
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image (fun t => sectorError (C t) t.2) hs
  let B := cosineSum (freqs F N) id b 0
  have h0 : 0 < B 0 := hB
  have hi0 : 0 ≤ sectorError (C i) i.2 := div_nonneg Metric.infDist_nonneg (by positivity)
  refine ⟨i,hi,normalized_delta F N b _ (by positivity) hB ?_⟩
  intro x
  change -(L * (sectorError (C i) i.2 + E)) * B 0 ≤ B x
  have hx : PowerArc S C L E (B 0) (B x) := harc x
  rcases hx with hm | ⟨j,hj,J,hmain,hJ,harg⟩
  · linarith [mul_nonneg (mul_nonneg hL.le hi0) h0.le]
  have hu : Metric.infDist (C j) quarterSector / j.2 * ‖J‖ ≤
      sectorError (C i) i.2 * (L * B 0) :=
    mul_le_mul (hmax j hj) hJ (norm_nonneg _) hi0
  have hv := div_le_div_of_nonneg_right (sector_product_lower (C := C j) harg)
    (show (0 : ℝ) < j.2 from Nat.cast_pos.mpr (hq j hj)).le
  rw [neg_div, mul_div_right_comm] at hv
  linarith

/-- No estimate on delta is assumed. The finite complete sum family and
its untruncated version are indexed by the same reduced fractions. -/
def PowerArcEstimates (h : ℤ[X]) (σ : ℝ) : Prop :=
  let k : ℝ := h.natDegree
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ᶠ N : ℕ in atTop,
    let x := powerScale h N
    ∃ (b : ℕ → ℝ) (S : Finset (ℕ × ℕ)) (C Cstar : ℕ × ℕ → ℂ),
      let B := cosineSum (freqs (values h) N) id b 0
      S.Nonempty ∧ (∀ i ∈ S, 0 < i.2) ∧ 0 < B 0 ∧
      (∀ t, PowerArc S C L (x^(-1 / (8*k^2))) (B 0) (B t)) ∧
      ∀ i ∈ S, Cstar i ∈ quarterSector ∧
        ‖C i - Cstar i‖ ≤ i.2 * (L * (powerCutoff k x ^ (-σ/2) * x^ε))

def PowerArcInputs (h : ℤ[X]) : Prop :=
  let k : ℝ := h.natDegree
  Counting.IsIntersective h → ∀ B : Finset ℕ, (∀ p, p ∈ B ↔ IsBad h p) →
  ∃ A : ℝ, 0 < A ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 / (4*k) →
    A * σ * badSum B k σ ≤ 1/2 → PowerArcEstimates h σ

theorem PowerArcEstimates.powerEstimates {h : ℤ[X]} {σ : ℝ}
    (inp : PowerArcEstimates h σ) : PowerEstimates h σ := by
  intro ε hε
  obtain ⟨L,hL,he⟩ := inp ε hε
  refine ⟨L,hL,?_⟩
  filter_upwards [he] with N hN
  obtain ⟨b,S,C,Cstar,hs,hq,hB,harc,herr⟩ := hN
  have hx : 0 ≤ powerScale h N := by unfold powerScale; positivity
  obtain ⟨i,hi,hd⟩ := circle_criterion (values h) N b S C L _ hs hq hL
    (Real.rpow_nonneg hx _) hB harc
  exact ⟨i.2,C i,Cstar i,hq i hi,(herr i hi).1,(herr i hi).2,hd⟩

theorem PowerArcInputs.powerInputs {h : ℤ[X]} (inp : PowerArcInputs h) : PowerInputs h := by
  intro hi B hb
  obtain ⟨A,hA,ha⟩ := inp hi B hb
  exact ⟨A,hA,fun σ hs hu he => (ha σ hs hu he).powerEstimates⟩

end Intersective
