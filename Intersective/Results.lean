import Intersective.Counting
import Intersective.GeneralLower
import Intersective.PowerCircle

/-! # Preliminary estimates and conditional reductions

The following deductions are conditional on the indicated inputs.
Theorem 3 is unconditional in Intersective.Counting.
-/
open Filter Polynomial Real Finset
noncomputable section
namespace Intersective

def StrongVdC (h : ℤ[X]) : Prop := ∃ c : ℝ, 0 < c ∧ PowerBound h c

def DiffBound (h : ℤ[X]) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, (D (values h) N : ℝ) ≤ C * (N:ℝ) ^ (1-c)

/-- The earlier estimate with a log-log loss. See Classification.lean for Theorem 1(i). -/
theorem theorem1_i {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hs : ¬ Symmetry h)
    (upper : QuasiInputs h) (lower : BadPrimeInput h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      exp (-C * lowerScale N) ≤ delta (values h) N ∧
      delta (values h) N ≤ exp (-c * log N ^ ((1:ℝ) /
        ((h.natDegree:ℝ) * ((h.natDegree:ℝ)-1)))) := by
  obtain ⟨B,hB,hl⟩ := general_lower hs lower
  obtain ⟨c,hc,hu⟩ := quasi_bound h hk upper
  exact ⟨c,B,hc,hB,hl.and hu⟩

/-- Theorem 1(ii). The lower bound is independent of the arc estimates. -/
theorem theorem1_ii {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h)
    (hs : Symmetry h) (upper : PowerArcInputs h) :
    (∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      b * (N:ℝ) ^ (-(1:ℝ) / h.natDegree) ≤ delta (values h) N) ∧ StrongVdC h :=
  ⟨power_lower h hk, power_saving hk hi hs upper.powerInputs⟩

/-- Theorem 2. The absence of bad primes allows σ = 1/(4k). -/
theorem theorem2 {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hs : StrongSymmetry h)
    (upper : PowerArcInputs h) : PowerBound h (strongExponent h.natDegree) :=
  strong_saving hk hs upper.powerInputs

theorem squarefree_corollary {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h)
    (hs : Counting.IsSimple h) (upper : PowerArcInputs h) :
    PowerBound h (strongExponent h.natDegree) :=
  theorem2 hk (squarefree_strong hi hs) upper

/-- Theorem 4. Squarefree cubics use the corollary to Theorem 2.
The repeated-root case uses the rational odd-multiplicity root and Theorem 1(ii). -/
theorem theorem4 {h : ℤ[X]} (hd : h.natDegree = 3) (hi : Counting.IsIntersective h)
    (upper : PowerArcInputs h) : StrongVdC h := by
  have hk : 2 ≤ h.natDegree := by omega
  by_cases hs : Counting.IsSimple h
  · exact ⟨strongExponent h.natDegree, by unfold strongExponent; positivity,
      squarefree_corollary hk hi hs upper⟩
  · exact (theorem1_ii hk hi (cubic_symmetry hd hi) upper).2

theorem PowerBound.difference {h : ℤ[X]} {c : ℝ} (hpow : PowerBound h c) :
    DiffBound h c := by
  obtain ⟨C,hC,h⟩ := hpow
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with N hb hN
  refine (vdc_bound _ _ hN).trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)
  rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
  exact le_of_eq (by ring)

theorem StrongVdC.difference {h : ℤ[X]} (hv : StrongVdC h) :
    ∃ c : ℝ, 0 < c ∧ DiffBound h c := by
  obtain ⟨c,hc,h⟩ := hv
  exact ⟨c,hc,h.difference⟩

/-- Three parts of the forbidden-differences corollary. -/
theorem differences {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h)
    (upper : PowerArcInputs h) :
    (Symmetry h → ∃ c : ℝ, 0 < c ∧ DiffBound h c) ∧
    (StrongSymmetry h → DiffBound h (strongExponent h.natDegree)) ∧
    (h.natDegree = 3 → ∃ c : ℝ, 0 < c ∧ DiffBound h c) :=
  ⟨fun hs => (theorem1_ii hk hi hs upper).2.difference,
   fun hs => (theorem2 hk hs upper).difference,
   fun hd => (theorem4 hd hi upper).difference⟩

theorem lowerScale_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, lowerScale N ≤ η * log N := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (show 0 < η ^ ((3:ℝ)/2) by positivity)
  filter_upwards [ht.eventually h, ht.eventually_ge_atTop 1] with N hlog hN
  let L := log N
  have hL : 1 ≤ L := hN
  have hp : 0 < L := by linarith
  change ‖log L‖ ≤ _ * ‖L ^ ((1:ℝ)/2)‖ at hlog
  rw [Real.norm_of_nonneg (log_nonneg hL), Real.norm_of_nonneg (by positivity)] at hlog
  change (L * log L) ^ ((2:ℝ)/3) ≤ η * L
  apply (Real.rpow_le_rpow (mul_nonneg hp.le (log_nonneg hL))
    (mul_le_mul_of_nonneg_left hlog hp.le) (by norm_num : (0:ℝ) ≤ 2/3)).trans
  rw [mul_left_comm, show L * L ^ ((1:ℝ)/2) = L ^ (1 + (1:ℝ)/2) by rw [Real.rpow_add hp, Real.rpow_one], Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hη.le, ← Real.rpow_mul hp.le]
  norm_num

/-- Qualitative classification in the introduction. The negative direction
requires only the Bad Primes input and the lower bound. -/
theorem classification {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h)
    (upper : PowerArcInputs h) (lower : BadPrimeInput h) : StrongVdC h ↔ Symmetry h := by
  refine ⟨?_, fun hs => (theorem1_ii hk hi hs upper).2⟩
  rintro ⟨c,hc,A,hA,hu⟩
  by_contra hs
  obtain ⟨B,hB,hb⟩ := general_lower hs lower
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN,h₁,h₂,h₃,h₄⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hu.and
    (hb.and ((lowerScale_small (by positivity : 0 < c/(2*B))).and
      (ht.eventually_gt_atTop (2 * log A / c)))))).exists
  have he := h₂.trans h₁
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_log hA, ← Real.exp_add, exp_le_exp] at he
  change 2 * log A / c < log N at h₄
  have h₅ : B * lowerScale N ≤ c/2 * log N := by
    refine (mul_le_mul_of_nonneg_left h₃ hB.le).trans_eq ?_
    field_simp
  linarith [(div_lt_iff₀ hc).mp h₄]

open scoped Classical in
/-- The exceptional proportion for the degree-uniform saving and
the corresponding forbidden-difference estimate. -/
theorem almost_all {k H : ℕ} (hk : 2 ≤ k) (hH : 1 ≤ H)
    (inp : ∀ h ∈ Counting.family k H, PowerArcInputs h) :
    (((Counting.family k H).filter (fun h => ¬(PowerBound h (strongExponent k) ∧
        DiffBound h (strongExponent k)))).card : ℝ) / (Counting.family k H).card ≤
      Counting.countingConstant k / H := by
  have hsub : ((Counting.family k H).filter (fun h => ¬(PowerBound h (strongExponent k) ∧
        DiffBound h (strongExponent k)))) ⊆ Counting.repeatedFamily k H := by
    intro h hm
    obtain ⟨hm,hn⟩ := mem_filter.mp hm
    obtain ⟨hd,_,hi⟩ := Counting.mem_family.mp hm
    refine mem_filter.mpr ⟨hm,fun hs => ?_⟩
    have hb := squarefree_corollary (hd.symm ▸ hk) hi hs (inp _ hm)
    rw [hd] at hb
    exact hn ⟨hb,hb.difference⟩
  have hl : (H : ℝ)^k ≤ (Counting.family k H).card := by
    exact_mod_cast (Counting.card_family_lower (H := H) (by omega : 1 ≤ k))
  have hh : 0 < (H:ℝ) := by positivity
  rw [div_le_div_iff₀ ((pow_pos hh k).trans_le hl) hh]
  apply (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card hsub)).trans (Counting.card_repeated_le hk H)) hh.le).trans
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact mul_le_mul_of_nonneg_left hl (Counting.countingConstant_nonneg k)

end Intersective
