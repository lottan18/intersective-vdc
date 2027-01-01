import Intersective.QuasiUpperDefs
import Intersective.UpperSupport

/-! # Support of the Section 6 witness

The lower cutoff is chosen once, independently of N. The upper cutoff
is exactly (N/(2aₖ))^(1/k), with an integer part only on the sum.
-/
noncomputable section
open Filter Polynomial Finset
namespace Intersective

theorem quasiX_power (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff) (N : ℕ) :
    2 * (h.leadingCoeff:ℝ) * (quasiX h N)^h.natDegree = N := by
  have ha' : 0 < (h.leadingCoeff:ℝ) := by exact_mod_cast ha
  rw [quasiX, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  field_simp

/-- Positivity and monotonicity from a fixed point onwards, with the
upper growth bound used to keep all frequencies at most N. -/
theorem quasi_lower_cutoff (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff) :
    let P := h.map (Int.castRingHom ℝ)
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ StrictMonoOn (fun x => P.eval x) (Set.Ici (n₀:ℝ)) ∧
      ∀ x : ℝ, n₀ ≤ x → 0 < P.eval x ∧ P.eval x ≤ 2 * h.leadingCoeff * x^h.natDegree := by
  intro P
  have hp : P.natDegree = h.natDegree :=
    natDegree_map_eq_of_injective (by exact Int.cast_injective) _
  have hl : P.leadingCoeff = (h.leadingCoeff : ℝ) :=
    leadingCoeff_map_of_injective (by exact Int.cast_injective) _
  have hpos : 0 < P.leadingCoeff := by rw [hl]; exact_mod_cast ha
  have hdeg : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hder : 0 < P.derivative.degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [natDegree_derivative]; omega)
  have hdpos : 0 ≤ P.derivative.leadingCoeff := by
    rw [leadingCoeff_derivative]
    positivity
  have hsame : P.degree = (X^h.natDegree : ℝ[X]).degree := by
    rw [degree_eq_natDegree (ne_zero_of_degree_gt hdeg), degree_X_pow, hp]
  have hratio := div_tendsto_atTop_leadingCoeff_div_of_degree_eq hsame
  simp only [leadingCoeff_X_pow, div_one, eval_pow, eval_X] at hratio
  have hall : ∀ᶠ x : ℝ in atTop, 0 < P.eval x ∧ 0 < P.derivative.eval x ∧
      P.eval x ≤ 2 * h.leadingCoeff * x^h.natDegree := by
    filter_upwards [(P.tendsto_atTop_of_leadingCoeff_nonneg hdeg hpos.le).eventually
        (eventually_gt_atTop 0),
      (P.derivative.tendsto_atTop_of_leadingCoeff_nonneg hder hdpos).eventually
        (eventually_gt_atTop 0),
      hratio.eventually (gt_mem_nhds (show P.leadingCoeff < 2 * (h.leadingCoeff:ℝ)
        by linarith)), eventually_gt_atTop 0] with x hx hd hu hx0
    exact ⟨hx,hd,(div_le_iff₀ (by positivity)).mp hu.le⟩
  obtain ⟨t,ht⟩ := eventually_atTop.mp hall
  obtain ⟨n₀,hn⟩ := exists_nat_gt (max t 0)
  have ht0 := (le_max_left _ _).trans hn.le
  have hn0 := (le_max_right _ _).trans_lt hn
  refine ⟨n₀, by exact_mod_cast hn0, ?_, fun x hx =>
    ⟨(ht x (ht0.trans hx)).1, (ht x (ht0.trans hx)).2.2⟩⟩
  apply strictMonoOn_of_deriv_pos (convex_Ici _) P.continuous.continuousOn
  intro x hx
  rw [Polynomial.deriv]
  exact (ht x (ht0.trans (interior_subset hx))).2.1

theorem quasi_support_range (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ N n : ℕ, n ∈ Icc n₀ ⌊quasiX h N⌋₊ →
      0 < h.eval (n:ℤ) ∧ h.eval (n:ℤ) ≤ N := by
  obtain ⟨n₀,h0,_,hg⟩ := quasi_lower_cutoff h hk ha
  refine ⟨n₀,h0,fun N n hn => ?_⟩
  have ha' : 0 < (h.leadingCoeff:ℝ) := by exact_mod_cast ha
  have hX : 0 ≤ quasiX h N := by unfold quasiX; positivity
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hnx := (Nat.le_floor_iff hX).mp hu
  have hgg := hg n (by exact_mod_cast hl)
  have hreal : (h.map (Int.castRingHom ℝ)).eval (n:ℝ) = ((h.eval (n:ℤ) : ℤ) : ℝ) := by simp
  rw [hreal] at hgg
  have htop := hgg.2.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hnx h.natDegree) (by positivity)).trans_eq
    (quasiX_power h hk ha N))
  exact ⟨by exact_mod_cast hgg.1, by exact_mod_cast htop⟩

/-- Collect the frequencies of the individual progressions and then
take their weighted sum. -/
theorem quasiB_support (h : ℤ[X]) (hi : Counting.IsIntersective h) {n₀ N : ℕ}
    (h0 : 1 ≤ n₀) (hs : ∀ n : ℕ, n ∈ Icc n₀ ⌊quasiX h N⌋₊ →
      0 < h.eval (n:ℤ) ∧ h.eval (n:ℤ) ≤ N) (V σ H : ℝ) :
    SupportedReal (values h) N (quasiB h hi n₀ V σ (quasiX h N) H) := by
  unfold quasiB
  apply SupportedReal.combine
  intro v _
  let s := (Icc n₀ ⌊quasiX h N⌋₊).filter (fun n => n % v = quasiResidue h hi v)
  let f (n : ℕ) := (h.eval (n:ℤ)).toNat
  let c (n : ℕ) := (v:ℝ) * quasiSmooth h.natDegree H n
  have hcast (n : ℕ) (hn : n ∈ s) : (f n:ℤ) = h.eval (n:ℤ) :=
    Int.toNat_of_nonneg (hs n (mem_filter.mp hn).1).1.le
  have hf (n : ℕ) (hn : n ∈ s) : f n ∈ freqs (values h) N := by
    have hr := (mem_filter.mp hn).1
    obtain ⟨hp,hu⟩ := hs n hr
    rw [← hcast n hn] at hp hu
    exact mem_freqs.mpr ⟨⟨by exact_mod_cast hp, by exact_mod_cast hu⟩,
      Or.inl ⟨hp.ne',n,h0.trans (mem_Icc.mp hr).1,(hcast n hn).symm⟩⟩
  apply (supportedReal_sum s f c hf).congr
  intro θ
  rw [quasiSum, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [← hcast n hn, Int.cast_natCast, show c n = _ from rfl,
    Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

/-- A change of sign does not change the allowed absolute frequencies. -/
theorem freqs_values_neg (h : ℤ[X]) (N : ℕ) :
    freqs (values (-h)) N = freqs (values h) N := by
  have hv (m : ℤ) : m ∈ values (-h) ↔ -m ∈ values h := by
    simp only [values, Set.mem_ofPred_eq, eval_neg, neg_ne_zero, neg_eq_iff_eq_neg]
  ext m
  rw [mem_freqs, mem_freqs, hv, hv, neg_neg, or_comm]

end Intersective
