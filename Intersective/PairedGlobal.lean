import Intersective.ProgressionArcs
import Intersective.PairedWeights

/-! # Applying the general circle argument to the pairs in Sections 7 and 8

The choices at different primes give the index set for each row.
The major and minor arc estimates use only the step bound and the
two elementary properties of the weights.
-/
noncomputable section
open Filter Finset Real Polynomial
namespace Intersective.Paired

def rows (F : Family) : SectionFour.Family := fun v =>
  ⟨RowChoice F v,inferInstance,inferInstance,rowResidue,step,residue_lt⟩

theorem rows_T (h : ℤ[X]) (F : Family) (v : ℕ) (a : ℤ) (q : ℕ) :
    SectionFour.T h (rows F) v a q = T h F v a q := rfl

theorem weights {V σ : ℝ} (hV : 1 ≤ V) (hσ : 0 ≤ σ) :
    SectionFour.Weights V (weight ⌊V⌋₊ σ) := by
  refine ⟨weight_one (Nat.floor_pos.mpr hV) _,fun v hv => ?_⟩
  exact (weight_bound (mem_Icc.mp hv).1 hσ).trans
    (div_le_div_of_nonneg_right (Nat.floor_le (zero_le_one.trans hV)) (Nat.cast_nonneg _))

theorem power_arcs {h : ℤ[X]} {F : Family} {σ : ℝ} (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) (g : Growth h.natDegree F)
    (hσ : 0 ≤ σ) (control : CompleteControl h (T h F) σ) : PowerArcEstimates h σ := by
  classical
  intro ε hε
  obtain ⟨M,hM,hstep⟩ := step_bound g
  obtain ⟨n₀,_,A,hA,hrows⟩ := SectionFour.arcs hk ha hM
  obtain ⟨K,_,hcontrol⟩ := control ε hε
  let L := max A K
  have hAL : A ≤ L := le_max_left _ _
  have hKL : K ≤ L := le_max_right _ _
  refine ⟨L,hA.trans_le hAL,?_⟩
  filter_upwards [hrows,hcontrol] with N hr hC
  let X := quasiX h N
  let V := quasiV h.natDegree X
  let Y := (h.leadingCoeff:ℝ) * X^(2/3:ℝ)
  let S := SectionFour.majorIndices Y
  let C := fun i : ℕ × ℕ => SectionFour.globalC h (rows F) ⌊V⌋₊ (weight ⌊V⌋₊ σ) i.1 i.2
  have ha' : 0 < (h.leadingCoeff:ℝ) := by exact_mod_cast ha
  have hX : 0 ≤ X := by unfold X quasiX; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  obtain ⟨hv,hne,hq,hf⟩ := hr
  have hV : 0 < V := zero_lt_one.trans_le hv
  obtain ⟨⟨w,hw⟩,hpos,harc⟩ := hf (rows F) _ (fun _ hv => hstep (mem_Icc.mp hv).1)
    (weights hv hσ)
  have hstar (i : ℕ × ℕ) (hi : i ∈ S) : ∃ z : ℂ, z ∈ quarterSector ∧
      ‖C i - z‖ ≤ i.2 * (L * (V ^ (-σ/2) * X^ε)) := by
    obtain ⟨hqi,_,hcop,hqx⟩ := (SectionFour.mem_majorIndices hY _).mp hi
    obtain ⟨z,hz,hz'⟩ := hC i.1 i.2 hqi (by simpa only [Int.natAbs_natCast] using hcop) hqx
    exact ⟨z,hz,hz'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hKL (by positivity : 0 ≤ V ^ (-σ/2) * X^ε)) (by positivity))⟩
  choose! Cstar hstar using hstar
  have hx : powerScale h N = X := by rw [powerScale,abs_of_pos ha']; rfl
  dsimp only
  rw [hx,neg_div]
  refine ⟨w,S,C,Cstar,hne,hq,by rw [hw]; exact hpos,?_,hstar⟩
  intro θ
  rw [hw,hw]
  have hE : 0 ≤ quasiErr h.natDegree X := by unfold quasiErr; positivity
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAL hE) hpos.le
  rcases harc θ with hm | ⟨i,hi,J,hmain,hJ,harg⟩
  · left
    rw [neg_mul] at hm ⊢
    exact (neg_le_neg hle).trans hm
  · exact Or.inr ⟨i,hi,J,(sub_le_sub_left hle _).trans hmain,
      hJ.trans (mul_le_mul_of_nonneg_right hAL hpos.le),harg⟩

end Intersective.Paired
