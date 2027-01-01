import Intersective.QuasiCRTFactors
import Intersective.QuasiTrim

/-! # Section 6. The sector estimate for the actual averaged complete sum -/
noncomputable section
open Real Polynomial Finset
namespace Intersective

/-- For the progressions through the given p-adic roots, the normalized
complete sum is close to the full product Z. This in turn is close to
the first quarter-sector, with the error coming from large denominators. -/
theorem QuasiRange.complete {h : ℤ[X]} {A c₀ L b : ℝ}
    (H : QuasiRange h.natDegree A c₀ L b) (hi : Counting.IsIntersective h)
    (hCN : ChenNechaev h.natDegree A) {V : ℝ} {q : ℕ} [NeZero q] {a : ℤ}
    (hcop : a.natAbs.Coprime q) (hqL : log q ≤ L) (hV : b * L ≤ log V) (hV0 : 0 < V) :
    let σ := c₀ / L ^ (1/(h.natDegree:ℝ))
    ∃ Z z : ℂ, ‖quasiC h hi ⌊V⌋₊ σ a q - Z‖ ≤ V^(-(σ/2)) ∧
      z ∈ quarterSector ∧
      ‖Z-z‖ ≤ h.leadingCoeff.natAbs * (quasiQ h.natDegree L)^(-(σ/(2*(h.natDegree:ℝ)))) := by
  intro σ
  obtain ⟨J,S,hl,hcrt⟩ := quasiT_factors H.hk hi H.hC hCN hcop
  have hh : h ≠ 0 := by
    have hk := H.hk
    rintro rfl
    simp at hk
  have ha := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hh)
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨z,hz,herr⟩ := H.sector hq ha hqL J S
    (fun p hp => (hl p hp).2.2) (fun p hp => (hl p hp).2.1)
  refine ⟨_,z,?_,hz,herr⟩
  exact H.truncate hq hqL hV hV0 J S (quasiWeight ⌊V⌋₊ σ)
    (fun v => quasiT h (quasiResidue h hi v) v a q)
    (fun p hp => ⟨(hl p hp).1,(hl p hp).2.1⟩)
    (fun v hv _ => hcrt v (mem_Icc.mp hv).1) (fun _ hd => divisorWeight_sum _ _ hd)

end Intersective
