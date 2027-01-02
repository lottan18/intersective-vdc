import Intersective.Classification

/-! # Theorem 1 · The two rates of decay (§§5, 7, 10) -/
noncomputable section
open Filter Polynomial Real
open scoped Classical
namespace Intersective.Paper

theorem theorem_1 {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) :
    ∃ c C A B : ℝ, 0 < c ∧ 0 < C ∧ 0 < A ∧ 0 < B ∧
      ∀ᶠ N : ℕ in atTop,
        (¬SeriesSymmetry h →
          exp (-C * (log N) ^ ((2:ℝ)/3)) ≤ delta (values h) N ∧
          delta (values h) N ≤ exp (-c * log N ^ ((1:ℝ) /
            ((h.natDegree:ℝ) * ((h.natDegree:ℝ)-1))))) ∧
        (SeriesSymmetry h →
          A * (N:ℝ) ^ (-(1:ℝ) / h.natDegree) ≤ delta (values h) N ∧
          delta (values h) N ≤ B * (N:ℝ) ^ (-c)) := by
  by_cases hs : SeriesSymmetry h
  · obtain ⟨⟨A,hA,hl⟩,c,hc,B,hB,hu⟩ := symmetry_bounds hk hi hs
    refine ⟨c,1,A,B,hc,one_pos,hA,hB,?_⟩
    filter_upwards [hl,hu] with N h₁ h₂
    exact ⟨fun hn => (hn hs).elim, fun _ => ⟨h₁,h₂⟩⟩
  · obtain ⟨c,C,hc,hC,hb⟩ := failure_bounds hk hi hs
    refine ⟨c,C,1,1,hc,hC,one_pos,one_pos,?_⟩
    filter_upwards [hb] with N hN
    exact ⟨fun _ => hN, fun hy => (hs hy).elim⟩

end Intersective.Paper
