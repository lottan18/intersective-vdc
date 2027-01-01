import Intersective.CircleMinimum
import Intersective.PrimeUniform
import Intersective.PrimeCRTSmoothed
import Intersective.PrimeProgression

/-! # Section 10.1. The shifted-prime bound

The theorems here isolate the precise analytic input from Baker and
Harman. The GRH deduction is upstream of that input and is checked
separately. The exponent loss is arbitrary in the final bounds.
-/

noncomputable section
open Filter Finset Real
namespace Intersective.Shifted

/-- The cosine polynomial obtained by collecting the frequencies p−1. -/
theorem normalized_sum (N : ℕ) {E : ℝ} (he : 0 ≤ E)
    (h0 : 0 < (witnessSum N 0).re) (hB : ∀ θ, -E ≤ (witnessSum N θ).re) :
    ∃ b : ℕ → ℝ, Witness primes N (E / (E + (witnessSum N 0).re)) b ∧
      ∀ θ : ℝ, cosineSum (freqs primes N) id b (E / (E + (witnessSum N 0).re)) θ =
        (E + (witnessSum N θ).re) / (E + (witnessSum N 0).re) := by
  obtain ⟨a,ha⟩ : SupportedReal primes N (witnessSum N) := support _ _ _
  have hh := normalize_witness primes N a (E / (witnessSum N 0).re)
    (div_nonneg he h0.le) (by rwa [ha]) (fun θ => by
      rw [ha,ha,neg_mul,div_mul_cancel₀ _ h0.ne']
      exact hB θ)
  have heq : (E / (witnessSum N 0).re) / (1 + E / (witnessSum N 0).re) =
      E / (E + (witnessSum N 0).re) := by
    rw [one_add_div h0.ne',div_div_div_cancel_right₀ h0.ne', add_comm]
  rw [heq] at hh
  refine ⟨_,hh,?_⟩
  intro θ
  have hZ : 0 < cosineSum (freqs primes N) id a 0 0 := by rwa [ha]
  have hθ := normalize_witness_eq primes N a (E / (witnessSum N 0).re) hZ θ
  dsimp only at hθ
  rw [heq] at hθ
  refine hθ.trans ?_
  rw [ha,ha,div_mul_cancel₀ _ h0.ne',add_mul,one_mul,div_mul_cancel₀ _ h0.ne',add_comm (witnessSum N 0).re]

/-- Choose the least constant E and only then apply the uniform lower estimate. -/
theorem least_normalized_sum (N : ℕ) {L : ℝ} (hl : 0 ≤ L)
    (h0 : 0 < (witnessSum N 0).re) (hB : ∀ θ, -L ≤ (witnessSum N θ).re) :
    ∃ E : ℝ, IsLeast {e : ℝ | 0 ≤ e ∧ ∀ θ, -e ≤ (witnessSum N θ).re} E ∧
      E ≤ L ∧ ∃ b : ℕ → ℝ, Witness primes N (E / (E + (witnessSum N 0).re)) b ∧
        ∀ θ : ℝ, cosineSum (freqs primes N) id b (E / (E + (witnessSum N 0).re)) θ =
          (E + (witnessSum N θ).re) / (E + (witnessSum N 0).re) := by
  obtain ⟨a,ha⟩ : SupportedReal primes N (witnessSum N) := support _ _ _
  obtain ⟨E,hE⟩ := SectionFive.least_constant (S := freqs primes N) a
  have h : IsLeast {e : ℝ | 0 ≤ e ∧ ∀ θ, -e ≤ (witnessSum N θ).re} E := by
    simpa only [ha] using hE
  exact ⟨E,h,h.2 ⟨hl,hB⟩,normalized_sum N h.1.1 h0 h.1.2⟩

theorem delta_height (hm : MajorEstimate) (hn : MinorEstimate) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, delta primes N ≤ height N^(-(1/7:ℝ)+ε) := by
  have he' : 0 < ε/2 := by positivity
  filter_upwards [at_zero_lower hm, uniform_lower hm hn he',height_tendsto.eventually_gt_atTop 0,
    height_tendsto.eventually (absorb (by linarith : -(1/7) + ε/2 < -(1/7)+ε) 2)]
    with N h0 hb hH ha
  let H := height N
  let E := H^(6/7+ε/2)
  have he0 : 0 < E := Real.rpow_pos_of_pos hH _
  obtain ⟨e,hmin,heE,b,hw,_⟩ := least_normalized_sum N he0.le (by linarith) hb
  refine (delta_le hw).trans ?_
  calc
    e / (e + (witnessSum N 0).re) ≤ E / (H/2) := by
      have : 0 < H := hH
      exact (div_le_div_of_nonneg_left hmin.1.1 (by positivity : 0 < H/2)
        (by unfold H; linarith [hmin.1.1])).trans (div_le_div_of_nonneg_right heE (by positivity))
    _ = 2 * H^(-(1/7)+ε/2) := by
      rw [show -(1/7)+ε/2 = 6/7+ε/2-1 by ring,Real.rpow_sub_one hH.ne']
      unfold E
      ring
    _ ≤ _ := ha

def ShiftedBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, delta primes N ≤ (N:ℝ)^(-(1/7:ℝ)+ε)

theorem shifted_of_arcs (hm : MajorEstimate) (hn : MinorEstimate) : ShiftedBound := by
  intro ε he
  let δ := min (ε/2) (1/14)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/14 := min_le_right _ _
  have hde : δ ≤ ε/2 := min_le_left _ _
  filter_upwards [delta_height hm hn hd,height_lower hd,eventually_ge_atTop 1]
    with N h hN hn'
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hn'
  refine h.trans ((Real.rpow_le_rpow_of_nonpos (by positivity) hN
    (by linarith : -(1/7:ℝ)+δ ≤ 0)).trans ?_)
  rw [← Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hN' (by nlinarith [sq_nonneg δ])

theorem shifted_of_smoothed (hc : SmoothedCharacter) : ShiftedBound :=
  shifted_of_arcs (major_estimate hc) (minor_estimate hc)

theorem shifted_of_bakerHarman (h : BakerHarman) : ShiftedBound :=
  shifted_of_smoothed (smoothedCharacter_of_bakerHarman h)

theorem ShiftedBound.differences (h : ShiftedBound) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (D primes N : ℝ) ≤ (N:ℝ)^(6/7+ε) := by
  filter_upwards [h (ε/2) (by positivity),eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (absorb (by linarith : 6/7+ε/2 < 6/7+ε) 2)] with N hb hN ha
  have hn : 0 < (N:ℝ) := by positivity
  refine (vdc_bound primes N hN).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)
  rw [mul_assoc,← Real.rpow_one_add' hn.le (by linarith : 1 + (-(1/7)+ε/2) ≠ 0),
    show 1 + (-(1/7)+ε/2) = 6/7+ε/2 by ring]
  exact ha

end Intersective.Shifted
