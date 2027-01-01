import Intersective.Witness
import Intersective.Symmetry
import Intersective.ValueCount

/-! §§7–8. Normalization and conversion of the complete-sum estimates
to the power saving. The analytic inputs are explicit hypotheses. -/
noncomputable section
open Polynomial Filter
namespace Intersective

def PowerBound (h : ℤ[X]) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, delta (values h) N ≤ C * (N:ℝ) ^ (-c)

def strongExponent (k : ℕ) : ℝ := 1 / (32 * (k:ℝ)^4)

def powerScale (h : ℤ[X]) (N : ℕ) : ℝ :=
  ((N : ℝ) / (2 * |(h.leadingCoeff : ℝ)|)) ^ (1 / (h.natDegree : ℝ))

def powerCutoff (k X : ℝ) := X ^ (1 / (2*k*(2*k-1)))

def badSum (B : Finset ℕ) (k σ : ℝ) :=
  ∑ p ∈ B, Real.log p * (p : ℝ) ^ (σ - 1 / k)

/-- For a maximizing reduced fraction, the sector assertion for C*, the
complete-sum error for C−C*, and the circle criterion. The factor X^ε
expresses the subpower loss. -/
def PowerEstimates (h : ℤ[X]) (σ : ℝ) : Prop :=
  let k : ℝ := h.natDegree
  ∀ ε : ℝ, 0 < ε →
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ N : ℕ in atTop,
      let x := powerScale h N
      ∃ (q : ℕ) (z w : ℂ), 0 < q ∧ |w.im| ≤ w.re ∧
        ‖z-w‖ ≤ q * (L * (powerCutoff k x ^ (-σ/2) * x^ε)) ∧
        delta (values h) N ≤ L * (Metric.infDist z {v : ℂ | |v.im| ≤ v.re} / q +
          x^(-1 / (8*k^2)))

def PowerInputs (h : ℤ[X]) : Prop :=
  let k : ℝ := h.natDegree
  Counting.IsIntersective h → ∀ B : Finset ℕ, (∀ p, p ∈ B ↔ IsBad h p) →
  ∃ A : ℝ, 0 < A ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 / (4*k) →
    A * σ * badSum B k σ ≤ 1/2 → PowerEstimates h σ

theorem power_sigma {h : ℤ[X]} (hk : 2 ≤ h.natDegree) {σ : ℝ} (hs : 0 < σ)
    (hu : σ ≤ 1 / (4 * (h.natDegree : ℝ))) (inp : PowerEstimates h σ) :
    PowerBound h (σ / (8 * (h.natDegree : ℝ)^3)) := by
  let k : ℝ := h.natDegree
  have hk2 : 2 ≤ k := by unfold k; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have ht : 0 < 2*k - 1 := by linarith
  have hs1 : σ ≤ 1 := hu.trans ((div_le_iff₀ (by positivity)).mpr (by change 1 ≤ 1 * (4*k); linarith))
  let e := -σ / (8*k^2)
  let r := 1 / (2*k*(2*k-1))
  have he : 0 < e - r * (-σ / 2) := by
    rw [show e - r * (-σ / 2) = σ / (8*k^2*(2*k-1)) by
      unfold e r
      field_simp [ht.ne', show k*2-1 ≠ 0 by linarith]
      ring]
    positivity
  obtain ⟨L,hL,hl⟩ := inp _ he
  let d := 2 * |(h.leadingCoeff : ℝ)|
  have hd : 0 < d := by
    have hz : h ≠ 0 := by intro hz; simp [hz] at hk
    have hc : (h.leadingCoeff : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hz)
    unfold d; positivity
  refine ⟨L * (L+1) / d ^ (-(σ / (8*k^3))), by positivity, ?_⟩
  filter_upwards [hl, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)] with N hN hNd
  obtain ⟨q,z,w,hq,hw,herr,hdelta⟩ := hN
  let x := powerScale h N
  have hx : 1 ≤ x := Real.one_le_rpow ((le_div_iff₀ hd).mpr (by simpa using hNd)) (by positivity)
  have hx0 : 0 < x := by linarith
  have hv : powerCutoff k x ^ (-σ/2) * x ^ (e - r * (-σ/2)) = x ^ e := by
    change (x ^ r) ^ _ * _ = _
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; ring_nf
  have hdist : Metric.infDist z {v : ℂ | |v.im| ≤ v.re} / q ≤ L * x ^ e := by
    rw [div_le_iff₀' (by positivity), ← hv]
    apply (Metric.infDist_le_dist_of_mem (show w ∈ {v : ℂ | |v.im| ≤ v.re} from hw)).trans
    rw [dist_eq_norm]
    exact herr
  have htail : x ^ (-1 / (8*k^2)) ≤ x ^ e :=
    Real.rpow_le_rpow_of_exponent_le hx
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hscale : x ^ e = (N : ℝ) ^ (-(σ / (8*k^3))) / d ^ (-(σ / (8*k^3))) := by
    change (((N : ℝ) / d) ^ (1 / k)) ^ e = _
    rw [← Real.rpow_mul (by positivity), show 1/k * e = -(σ / (8*k^3)) by
      unfold e; field_simp, Real.div_rpow (by positivity) hd.le]
  apply hdelta.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hdist htail) hL.le).trans
  change L * (L * x ^ e + x ^ e) ≤ L * (L+1) / d ^ (-(σ / (8*k^3))) * (N : ℝ) ^ (-(σ / (8*k^3)))
  rw [hscale]
  exact le_of_eq (by ring)

theorem strong_saving {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hs : StrongSymmetry h)
    (inp : PowerInputs h) : PowerBound h (strongExponent h.natDegree) := by
  obtain ⟨A,_,ha⟩ := inp hs.isIntersective ∅ (by
    intro p
    simp only [Finset.notMem_empty, false_iff, IsBad]
    exact fun ⟨hp,hp'⟩ => hp' (hs p))
  have hp : 0 < (h.natDegree : ℝ) := by positivity
  have ht := power_sigma hk (by positivity) le_rfl (ha _ (by positivity) le_rfl (by simp [badSum]))
  rwa [show 1 / (4 * (h.natDegree : ℝ)) / (8 * (h.natDegree : ℝ)^3) =
    strongExponent h.natDegree by unfold strongExponent; field_simp; ring] at ht

theorem squarefree_saving {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h)
    (hs : Counting.IsSimple h) (inp : PowerInputs h) : PowerBound h (strongExponent h.natDegree) :=
  strong_saving hk (squarefree_strong hi hs) inp

theorem power_saving {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h)
    (hs : Symmetry h) (inp : PowerInputs h) : ∃ c : ℝ, 0 < c ∧ PowerBound h c := by
  classical
  obtain ⟨T,hT⟩ := hs
  let B := (Finset.range (T+1)).filter (IsBad h)
  have hb (p : ℕ) : p ∈ B ↔ IsBad h p := by
    unfold B; rw [Finset.mem_filter]
    refine ⟨And.right, fun hp => ⟨Finset.mem_range.mpr ?_,hp⟩⟩
    obtain ⟨i,hn⟩ := hp
    by_contra! he
    exact hn (hT p (by omega))
  obtain ⟨A,hA,ha⟩ := inp hi B hb
  let k : ℝ := h.natDegree
  have hk0 : 0 < k := by unfold k; positivity
  let M := ∑ p ∈ B, |Real.log p|
  have hm : 0 ≤ M := by unfold M; positivity
  let σ := min (1/(4*k)) ((1/2)/(A*(M+1)))
  have hs0 : 0 < σ := by unfold σ; positivity
  have hu : σ ≤ 1 / (4*k) := min_le_left _ _
  refine ⟨σ/(8*k^3),by positivity,power_sigma hk hs0 hu (ha σ hs0 hu ?_)⟩
  have hsum : badSum B k σ ≤ M := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨i,_⟩ := (hb p).mp hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast i.out.one_le
    have hn : σ ≤ 1 / k := hu.trans (one_div_le_one_div_of_le hk0 (by linarith))
    exact (mul_le_of_le_one_right (Real.log_nonneg hp1)
      (Real.rpow_le_one_of_one_le_of_nonpos hp1 (sub_nonpos.mpr hn))).trans (le_abs_self _)
  have hlo : σ ≤ (1/2)/(A*(M+1)) := min_le_right _ _
  apply (mul_le_mul_of_nonneg_left (hsum.trans (show M ≤ M+1 by linarith))
    (mul_pos hA hs0).le).trans
  rw [mul_assoc, mul_left_comm]
  exact (le_div_iff₀ (by positivity)).mp hlo

end Intersective
