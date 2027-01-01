import ExternalPNT.ArithmeticProgressionChebyshevPNT

/-!
# Appendix B.2 and the prime product in §9

The arithmetic input comes from the squares archive. We first obtain the
counting form of the fixed-progression PNT. The proof of Lemma B.2 starts
from that counting form, applies partial summation, and splits at √y.
-/

namespace Intersective

open Filter Finset Asymptotics

/-- The set of primes used in the square lower bound. -/
noncomputable def squarePrimes (y : ℝ) : Finset ℕ :=
  (Finset.Iic ⌊y⌋₊).filter (fun p => p.Prime ∧ p % 4 = 3)

theorem mem_squarePrimes {y : ℝ} {p : ℕ} :
    p ∈ squarePrimes y ↔ p ≤ ⌊y⌋₊ ∧ p.Prime ∧ p % 4 = 3 := by
  simp only [squarePrimes, Finset.mem_filter, Finset.mem_Iic]

theorem squarePrimes_log_sum (y : ℝ) :
    Real.log ((∏ p ∈ squarePrimes y, p : ℕ) : ℝ) =
      ∑ p ∈ squarePrimes y, Real.log (p : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (mem_squarePrimes.mp hp).2.1.ne_zero

private theorem squarePrimes_theta :
    (fun y => ∑ p ∈ squarePrimes y, Real.log (p : ℝ)) = Erdos279.progressionTheta 4 3 := by
  funext y
  simp only [squarePrimes, Erdos279.progressionTheta, Finset.sum_filter]
  norm_num only [Nat.reduceMod]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hprime : p.Prime <;> by_cases hmod : p % 4 = 3 <;> simp [hprime, hmod]

open MeasureTheory

/-- The function π₃ from Appendix B.2. -/
noncomputable def squarePrimeCount (y : ℝ) : ℝ := (squarePrimes y).card

/- The archive supplies the PNT in its log-weighted form. To state the input in
counting form, bound the loss from replacing log p by log y by the corresponding
loss for all primes. -/
private theorem prime_log_loss :
    (fun y : ℝ => (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log y - Chebyshev.theta y)
      =o[atTop] (fun y => y) := by
  have h := Chebyshev.integral_theta_div_log_sq_isLittleO.mul_isBigO
    (isBigO_refl Real.log atTop)
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hy]
    have : 0 < Real.log y := Real.log_pos (by linarith)
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    exact div_mul_cancel₀ _ (Real.log_pos hy).ne'

/-- The prime number theorem in the reduced class 3 modulo 4, in counting form. -/
theorem squarePrimeCount_asymptotic :
    squarePrimeCount ~[atTop] (fun y => y / (2 * Real.log y)) := by
  let θ := Erdos279.progressionTheta 4 3
  have hθ : θ ~[atTop] (fun y => y / 2) := by
    have hphi : Nat.totient 4 = 2 := by decide
    simpa [hphi] using Erdos279.progressionTheta_isEquivalent (q := 4) (a := 3)
      (by decide) (by decide)
  let loss := fun y => squarePrimeCount y * Real.log y - θ y
  have hle : loss =O[atTop] (fun y : ℝ =>
      (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log y - Chebyshev.theta y) := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    have hsub : squarePrimes y ⊆ Nat.primesLE ⌊y⌋₊ := by
      intro p hp
      obtain ⟨hp, hprime, _⟩ := mem_squarePrimes.mp hp
      exact Nat.mem_primesLE.mpr ⟨hp, hprime⟩
    have hnn (p : ℕ) (hp : p ∈ Nat.primesLE ⌊y⌋₊) :
        0 ≤ Real.log y - Real.log p := by
      obtain ⟨hp, hprime⟩ := Nat.mem_primesLE.mp hp
      exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hprime.pos)
        ((Nat.cast_le.mpr hp).trans (Nat.floor_le hy)))
    have he (s : Finset ℕ) : (s.card : ℝ) * Real.log y - ∑ p ∈ s, Real.log p =
        ∑ p ∈ s, (Real.log y - Real.log p) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change ‖squarePrimeCount y * Real.log y - Erdos279.progressionTheta 4 3 y‖ ≤ _
    rw [← squarePrimes_theta, squarePrimeCount, Chebyshev.theta_eq_sum_primesLE,
      ← Nat.primesLE_card_eq_primeCounting, he, he, Real.norm_of_nonneg (Finset.sum_nonneg
        (fun p hp => hnn p (hsub hp))), Real.norm_of_nonneg (Finset.sum_nonneg hnn)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
  have hloss : loss =o[atTop] (fun y => y / 2) :=
    (hle.trans_isLittleO prime_log_loss).trans_isBigO
      (Erdos279.isTheta_self_div_const_ap (by norm_num : (2 : ℝ) ≠ 0)).1
  have hmain := (hθ.add_isLittleO hloss).div
    (IsEquivalent.refl : Real.log ~[atTop] Real.log)
  refine (hmain.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    simp only [Pi.div_apply, Pi.add_apply, loss]
    rw [add_sub_cancel, mul_div_cancel_right₀ _ (Real.log_pos hy).ne']
  · exact Eventually.of_forall (fun y => (by simp only [Pi.div_apply]; ring))

private noncomputable def squarePrimeIndicator (p : ℕ) : ℝ :=
  if p.Prime ∧ p % 4 = 3 then 1 else 0

private theorem squarePrimeCount_sum (y : ℝ) :
    squarePrimeCount y = ∑ p ∈ Finset.Icc 0 ⌊y⌋₊, squarePrimeIndicator p := by
  have h : Finset.Icc 0 ⌊y⌋₊ = Finset.Iic ⌊y⌋₊ := by ext; simp
  rw [h, squarePrimeCount, squarePrimes]
  simp only [squarePrimeIndicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Partial summation for the prime indicator, with log as the weight. -/
theorem squarePrimes_partial_summation {y : ℝ} (hy : 2 ≤ y) :
    (∑ p ∈ squarePrimes y, Real.log p) = squarePrimeCount y * Real.log y -
      ∫ t in 2..y, squarePrimeCount t / t := by
  have h : Finset.Icc 0 ⌊y⌋₊ = Finset.Iic ⌊y⌋₊ := by ext; simp
  trans ∑ p ∈ Finset.Icc 0 ⌊y⌋₊, Real.log p * squarePrimeIndicator p
  · rw [h, squarePrimes, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun p _ => by simp [squarePrimeIndicator])
  rw [sum_mul_eq_sub_integral_mul₁ squarePrimeIndicator
    (by simp [squarePrimeIndicator]) (by simp [squarePrimeIndicator]) y
    (fun z ⟨hz, _⟩ => Real.differentiableAt_log (by linarith)) ?hint,
    ← intervalIntegral.integral_of_le hy, ← squarePrimeCount_sum, mul_comm]
  case hint =>
    rw [Real.deriv_log']
    refine ContinuousOn.integrableOn_Icc ?_
    fun_prop (disch := grind)
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Real.deriv_log, ← squarePrimeCount_sum, mul_comm, div_eq_mul_inv]

private theorem squarePrimeCount_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => squarePrimeCount t / t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  simp_rw [squarePrimeCount_sum, div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹]
  refine integrableOn_mul_sum_Icc _ (by linarith) ?_
  refine ContinuousOn.integrableOn_Icc ?_
  fun_prop (disch := grind)

private theorem squarePrimeCount_le {t : ℝ} (ht : 0 ≤ t) : squarePrimeCount t ≤ t := by
  have hsub : squarePrimes t ⊆ Finset.Ioc 0 ⌊t⌋₊ := by
    intro p hp
    obtain ⟨hp, hprime, _⟩ := mem_squarePrimes.mp hp
    exact Finset.mem_Ioc.mpr ⟨hprime.pos, hp⟩
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Ioc, Nat.sub_zero] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le ht)

/-- Split the integral at √y. Below √y use π₃(t) ≤ t. Above √y use
π₃(t) ≤ t / log t and log t ≥ (log y) / 2. -/
theorem squarePrimeCount_integral_bound :
    ∀ᶠ y : ℝ in atTop, (∫ t in 2..y, squarePrimeCount t / t) ≤
        Real.sqrt y + 2 * (y / Real.log y) := by
  have hupper : ∀ᶠ t : ℝ in atTop, squarePrimeCount t ≤ t / Real.log t := by
    obtain ⟨f, hf, heq⟩ := squarePrimeCount_asymptotic.exists_eq_mul
    filter_upwards [heq, hf.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_gt_atTop (1 : ℝ)] with t ht hf₂ ht₁
    simp only [Pi.mul_apply] at ht
    rw [ht]
    have : 0 < Real.log t := Real.log_pos ht₁
    calc
      _ ≤ 2 * (t / (2 * Real.log t)) := by gcongr
      _ = _ := by field_simp
  obtain ⟨A, hA⟩ := eventually_atTop.mp hupper
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop A] with y hy hyA
  have hs : 2 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by linarith)
  have hsy : Real.sqrt y ≤ y := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have h1 := squarePrimeCount_integrable le_rfl hs
  have h2 := squarePrimeCount_integrable hs hsy
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∫ _t in (2 : ℝ)..Real.sqrt y, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hs h1 (by simp) ?_
        intro t ht
        exact (div_le_iff₀ (by linarith [ht.1] : 0 < t)).mpr
          (by rw [one_mul]; exact squarePrimeCount_le (by linarith [ht.1]))
      _ ≤ Real.sqrt y := by simp
  · calc
      _ ≤ ∫ _t in Real.sqrt y..y, 2 / Real.log y := by
        refine intervalIntegral.integral_mono_on hsy h2 (by simp) ?_
        intro t ht
        have ht₁ : 1 < t := by linarith [ht.1]
        have ht₀ : 0 < t := by linarith
        have htlog : 0 < Real.log t := Real.log_pos ht₁
        have hlt := Real.log_le_log (by linarith : 0 < Real.sqrt y) ht.1
        rw [Real.log_sqrt (by linarith)] at hlt
        calc
          _ ≤ t / Real.log t / t := div_le_div_of_nonneg_right
            (hA t (hyA.trans ht.1)) ht₀.le
          _ ≤ 2 / Real.log y := by field_simp; linarith
      _ ≤ 2 * (y / Real.log y) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp
        linarith [Real.sqrt_nonneg y]

theorem squarePrimeCount_integral_isLittleO :
    (fun y : ℝ => ∫ t in 2..y, squarePrimeCount t / t) =o[atTop] (fun y => y) := by
  have hs : Real.sqrt =o[atTop] (fun y => y) := by
    refine IsBigO.trans_isLittleO ?_ Erdos279.isLittleO_sqrt_mul_log_atTop
    apply IsBigO.of_bound'
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with t ht
    rw [norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) (ht.trans (Real.le_norm_self _))
  have hlog : (fun y : ℝ => y / Real.log y) =o[atTop] (fun y => y) := by
    refine (isLittleO_iff_tendsto' (Eventually.of_forall (fun y hy => by simp [hy]))).mpr ?_
    refine Tendsto.congr' (f₁ := fun y => (Real.log y)⁻¹) ?_
      Real.tendsto_log_atTop.inv_tendsto_atTop
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    field_simp
  refine IsBigO.trans_isLittleO ?_ (hs.add (hlog.const_mul_left 2))
  apply IsBigO.of_bound'
  filter_upwards [eventually_ge_atTop (2 : ℝ), squarePrimeCount_integral_bound] with y hy hy'
  have hnn : 0 ≤ ∫ t in 2..y, squarePrimeCount t / t := by
    refine intervalIntegral.integral_nonneg hy ?_
    intro t ht
    exact div_nonneg (Nat.cast_nonneg _) (by linarith [ht.1])
  rw [Real.norm_of_nonneg hnn]
  exact hy'.trans (Real.le_norm_self _)

/-- Appendix B.2. The logarithm of the product is asymptotic to y/2. -/
theorem squarePrimes_log_prod :
    (fun y : ℝ => Real.log ((∏ p ∈ squarePrimes y, p : ℕ) : ℝ)) ~[atTop]
      (fun y => y / 2) := by
  have hmain : (fun y => squarePrimeCount y * Real.log y) ~[atTop]
      (fun y => y / 2) := by
    refine (squarePrimeCount_asymptotic.mul
      (IsEquivalent.refl : Real.log ~[atTop] Real.log)).congr_right ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have : 0 < Real.log y := Real.log_pos hy
    simp only [Pi.mul_apply]
    field_simp
  have herr := squarePrimeCount_integral_isLittleO.trans_isBigO
    (Erdos279.isTheta_self_div_const_ap (by norm_num : (2 : ℝ) ≠ 0)).1
  refine (hmain.sub_isLittleO herr).congr_left ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
  rw [squarePrimes_log_sum, squarePrimes_partial_summation hy]
  rfl

/-- Section 9. At y = 4 log X, the product Q is eventually larger than X. -/
theorem squarePrimes_product :
    ∀ᶠ X : ℕ in atTop, X < ∏ p ∈ squarePrimes (4 * Real.log X), p := by
  have hquarter : ∀ᶠ y : ℝ in atTop,
      y / 4 < Real.log ((∏ p ∈ squarePrimes y, p : ℕ) : ℝ) := by
    obtain ⟨f, hf, heq⟩ := squarePrimes_log_prod.exists_eq_mul
    have hhalf : ∀ᶠ y in atTop, (1 / 2 : ℝ) < f y :=
      hf.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [heq, hhalf, eventually_gt_atTop (0 : ℝ)] with y hy hfy hypos
    simp only [Pi.mul_apply] at hy
    rw [hy]
    nlinarith
  have hcut : Tendsto (fun X : ℕ => 4 * Real.log X) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  filter_upwards [hcut.eventually hquarter, eventually_gt_atTop 0] with X hX hpos
  have hQ : 0 < ∏ p ∈ squarePrimes (4 * Real.log X), p :=
    Finset.prod_pos fun p hp => (mem_squarePrimes.mp hp).2.1.pos
  have hlog : Real.log X < Real.log ((∏ p ∈ squarePrimes (4 * Real.log X), p : ℕ) : ℝ) := by
    linarith
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog

end Intersective
