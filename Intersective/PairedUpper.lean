import Intersective.PairedTrim
import Intersective.WeightedProgressionsRows
import Intersective.PairedLocalBounds
import Intersective.SeriesConverse
import Intersective.QuasiUpper

/-! # Sections 7 and 8 from the two finite-field estimates

The first column at large primes uses the estimates from Appendices D and E.
The same σ and the same constant Aₖ are used for both upper bounds.
-/
noncomputable section
open Polynomial Real
namespace Intersective.Paired

/-- A bound for the average in Corollary E.1 before inserting the point count. -/
def AverageEstimate (k : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (h : (ZMod p)[X]),
    4*k^2 < p → h.derivative ≠ 0 → h.natDegree ≤ k → ∀ a : ZMod p, a ≠ 0 →
      ‖pairAverage h a‖ ≤ 6 * (k : ℝ)^2 * √p / (pairSet h).card

theorem average_of_chalkSmith (k : ℕ) (hC : ChalkSmithEstimate) : AverageEstimate k :=
  fun _ _ _ _ hd hk _ ha => pairAverage_bound_of_estimate hC hd hk ha

/-- The positive leading coefficient case, with the bad set specified
only by the condition that every other prime is good. -/
theorem arcs_of_good {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff)
    (hi : Counting.IsIntersective h) (B : Finset ℕ)
    (hgood : ∀ (p : ℕ) [Fact p.Prime], p ∉ B → SymmetricAt h p)
    (schmidt : SchmidtBound) (avg : AverageEstimate h.natDegree) :
    ∃ A : ℝ, 0 < A ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1/(4*(h.natDegree:ℝ)) →
      A * σ * badSum B h.natDegree σ ≤ 1/2 → PowerArcEstimates h σ := by
  let k : ℝ := h.natDegree
  let C := k * max (k+1) (k^3)
  have hk2 : 2 ≤ k := by unfold k; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hC : 0 < C := by unfold C; positivity
  have hcn : ChenNechaev h.natDegree C := chenNechaev (by omega)
  obtain ⟨X₀,hX⟩ := case_four_of_average schmidt h.natDegree avg
  obtain ⟨F,g,loc⟩ := local_family hk hi hgood hC.le hcn (by
    refine ⟨max X₀ h.natDegree, ?_⟩
    intro p hp hx hs hg
    obtain ⟨hx₀,hkp⟩ := max_lt_iff.mp hx
    exact hX p h hx₀ le_rfl hkp hs hg)
  have hA : 0 < quasiA k C := by
    apply div_pos hC
    exact sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
      exact neg_lt_zero.mpr (by positivity)))
  refine ⟨quasiA k C,hA,fun σ hs hu hsmall => ?_⟩
  exact power_arcs hk ha g hs.le
    (complete_control hk ha hC.le hcn g loc (T_factors_progressions h g) hs hu hsmall)

theorem symmetric_neg {h : ℤ[X]} {p : ℕ} [Fact p.Prime] (hs : SymmetricAt h p) :
    SymmetricAt (-h) p := by
  obtain ⟨f,g,hf,hg,he,hn⟩ := hs.toSeriesSymmetricAt
  refine SeriesSymmetricAt.toSymmetricAt ⟨f,g,?_⟩
  simp only [OppositeSeries, map_neg, hf, hg, neg_zero, he, neg_neg]
  rw [he] at hn
  simpa using hn

theorem arcs_of_curves {h : ℤ[X]} (hk : 2 ≤ h.natDegree)
    (schmidt : SchmidtBound) (avg : AverageEstimate h.natDegree) :
    PowerArcInputs h := by
  intro hi B hB
  have hgood (p : ℕ) [hp : Fact p.Prime] (hb : p ∉ B) : SymmetricAt h p :=
    Classical.byContradiction fun hn => hb ((hB p).mpr ⟨hp,hn⟩)
  rcases lt_or_ge 0 h.leadingCoeff with ha | ha
  · exact arcs_of_good hk ha hi B hgood schmidt avg
  have hh : h ≠ 0 := by rintro rfl; simp at hk
  have ha' : 0 < (-h).leadingCoeff := by
    rw [leadingCoeff_neg, neg_pos]
    exact ha.lt_of_ne (leadingCoeff_ne_zero.mpr hh)
  have hi' : Counting.IsIntersective (-h) := by
    intro q hq
    obtain ⟨n,hn⟩ := hi q hq
    exact ⟨n,by rwa [eval_neg, dvd_neg]⟩
  have hk' : 2 ≤ (-h).natDegree := by simpa only [natDegree_neg] using hk
  have avg' : AverageEstimate (-h).natDegree := by simpa only [natDegree_neg] using avg
  have hneg := arcs_of_good hk' ha' hi' B
    (fun p _ hb => symmetric_neg (hgood p hb)) schmidt avg'
  simpa only [PowerArcEstimates, powerScale, natDegree_neg, leadingCoeff_neg, Int.cast_neg,
    abs_neg, freqs_values_neg] using hneg

end Intersective.Paired
