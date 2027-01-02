import Intersective.SeriesEvaluation
import Intersective.SeriesConverse
import Intersective.Lifting

/-!
# Opposite values in arbitrarily high powers of p

In the forward implication we can
take points on the two paths with exactly the same parameter. For the
converse at large p the first power of p alone suffices.
-/

noncomputable section
open Polynomial Filter PadicInt
open scoped Topology
namespace Intersective
open SeriesEvaluation
variable {p : ℕ} [Fact p.Prime] {h : ℤ[X]} {f g : PowerSeries ℤ_[p]}

/-- The paths converge and the values cancel everywhere on pℤₚ. -/
theorem OppositeSeries.evaluate (hs : OppositeSeries h f g) {t : ℤ_[p]}
    (ht : (p:ℤ_[p]) ∣ t) :
    HasSum (fun n => PowerSeries.coeff n f * t^n) (atPoint ht f) ∧
    HasSum (fun n => PowerSeries.coeff n g * t^n) (atPoint ht g) ∧
    aeval (atPoint ht f) h = -aeval (atPoint ht g) h := by
  refine ⟨converges ht f,converges ht g,?_⟩
  rw [SeriesExpansion.aeval_hom,SeriesExpansion.aeval_hom,hs.2.2.1,map_neg]

/-- For all sufficiently small nonzero t both values are nonzero. -/
theorem OppositeSeries.nonvanishing (hs : OppositeSeries h f g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {t : ℤ_[p]} (ht : (p:ℤ_[p]) ∣ t), t ≠ 0 → ‖t‖ < ε →
      aeval (atPoint ht f) h ≠ 0 ∧ aeval (atPoint ht g) h ≠ 0 := by
  obtain ⟨ε,he,hn⟩ := SeriesEvaluation.nonvanishing hs.2.2.2
  refine ⟨ε,he,fun {t} ht ht0 hte => ?_⟩
  have hf : aeval (atPoint ht f) h ≠ 0 := by
    rw [SeriesExpansion.aeval_hom]; exact hn ht ht0 hte
  exact ⟨hf,fun h0 => hf (by rw [(hs.evaluate ht).2.2,h0,neg_zero])⟩

/-- As a consequence, opposite nonzero values occur arbitrarily close to zero. -/
def OppositeValuesAt (h : ℤ[X]) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ x y : ℤ_[p],
    aeval x h = -aeval y h ∧ (p:ℤ_[p])^m ∣ aeval x h ∧ aeval x h ≠ 0

def OppositeValues (h : ℤ[X]) : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], N < p → OppositeValuesAt h p

private theorem small_parameter {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℤ_[p], (p:ℤ_[p]) ∣ t ∧ (p:ℤ_[p])^m ∣ t ∧ t ≠ 0 ∧ ‖t‖ < ε := by
  have htend : Tendsto (fun n : ℕ => (p:ℤ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((norm_lt_one_iff_dvd (p:ℤ_[p])).mpr (dvd_refl _))
  obtain ⟨n,hn,hsmall⟩ := ((eventually_ge_atTop m).and
    (htend.eventually (Metric.ball_mem_nhds _ he))).exists
  refine ⟨(p:ℤ_[p])^n,dvd_pow_self _ (by omega),pow_dvd_pow _ hn,
    pow_ne_zero _ (NeZero.ne (p:ℤ_[p])),?_⟩
  simpa only [Metric.mem_ball,dist_zero_right] using hsmall

private theorem parameter_dvd (hf : aeval (PowerSeries.constantCoeff f) h = 0)
    {t : ℤ_[p]} (ht : (p:ℤ_[p]) ∣ t) : t ∣ aeval (atPoint ht f) h := by
  rw [SeriesExpansion.aeval_hom]
  obtain ⟨y,hy⟩ := expansion ht (aeval f h)
  have hz : PowerSeries.constantCoeff (aeval f h) = 0 := by
    rw [← SeriesExpansion.aeval_hom,hf]
  exact ⟨y,by rw [hy,hz,zero_add]⟩

theorem SeriesSymmetricAt.oppositeValues (hs : SeriesSymmetricAt h p) : OppositeValuesAt h p := by
  obtain ⟨f,g,hfg⟩ := hs
  obtain ⟨ε,he,hε⟩ := hfg.nonvanishing
  intro m hm
  obtain ⟨t,ht,hd,ht0,hsmall⟩ := small_parameter (p:=p) hm he
  exact ⟨atPoint ht f, atPoint ht g, (hfg.evaluate ht).2.2,
    hd.trans (parameter_dvd hfg.1 ht), (hε ht ht0 hsmall).1⟩

/-- Approximation by ordinary integers modulo p^(j+1) preserves the
first digit of a value of order j. -/
theorem first_digit_of_padic {x u : ℤ_[p]} {j : ℕ} (hj : 1 ≤ j)
    (hu : toZMod u ≠ 0) (he : aeval x h = (p:ℤ_[p])^j * u) :
    toZMod u ∈ firstDigits h p := by
  let n := (x.appr (j+1) : ℤ)
  have hd : (p:ℤ_[p])^(j+1) ∣ x - (n:ℤ_[p]) := by
    simpa [n,Ideal.mem_span_singleton] using appr_spec (j+1) x
  have hh : aeval (n:ℤ_[p]) h = ((h.eval n:ℤ) : ℤ_[p]) := by
    simp [aeval_def, eval₂_eq_eval_map]
  have hval : (p:ℤ_[p])^(j+1) ∣ aeval x h - aeval (n:ℤ_[p]) h := by
    exact hd.trans (sub_dvd_aeval_sub _ _ _)
  obtain ⟨w,hw⟩ := hval
  rw [he,hh,pow_succ] at hw
  have hq : ((h.eval n:ℤ) : ℤ_[p]) = (p:ℤ_[p])^j * (u-p*w) := by
    rw [mul_sub,← mul_assoc,← hw]
    ring
  obtain ⟨b,hb⟩ := (pow_p_dvd_int_iff (p:=p) j (h.eval n)).mp ⟨_,hq⟩
  refine ⟨hu,n,j,b,hj,hb,?_⟩
  rw [hb,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hq
  have hb' := mul_left_cancel₀ (pow_ne_zero j (NeZero.ne (p:ℤ_[p]))) hq
  rw [← map_intCast toZMod b,hb']
  simp

/-- The implication from opposite power series to opposite values. -/
theorem opposite_digits_of_values (hv : OppositeValuesAt h p) :
    ∃ x ∈ firstDigits h p, -x ∈ firstDigits h p := by
  obtain ⟨x,y,he,hd,hx⟩ := hv 1 le_rfl
  let j := (aeval x h).valuation
  let u : ℤ_[p] := unitCoeff hx
  have hu : toZMod u ≠ 0 := ((unitCoeff hx).isUnit.map toZMod).ne_zero
  have hx' : aeval x h = (p:ℤ_[p])^j * u := by rw [mul_comm]; exact unitCoeff_spec hx
  have hj : 1 ≤ j := by
    by_contra! ht
    rw [show j = 0 by omega,pow_zero,one_mul] at hx'
    rw [pow_one,hx'] at hd
    obtain ⟨a,ha⟩ := hd
    exact hu (by rw [ha];simp)
  refine ⟨_,first_digit_of_padic hj hu hx',?_⟩
  rw [← map_neg]
  exact first_digit_of_padic (x:=y) hj (by rw [map_neg];exact neg_ne_zero.mpr hu)
    (by rw [mul_neg,← hx',he,neg_neg])

theorem OppositeSeries.opposite_digits (hs : OppositeSeries h f g) :
    ∃ x ∈ firstDigits h p, -x ∈ firstDigits h p :=
  opposite_digits_of_values (SeriesSymmetricAt.oppositeValues ⟨f,g,hs⟩)

/-- Opposite p-adic values and formal paths are equivalent at all sufficiently large primes. -/
theorem eventually_opposite_values_iff (hn : h ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], OppositeValuesAt h p ↔ SeriesSymmetricAt h p := by
  filter_upwards [lifting hn] with p hp
  intro hprime
  exact ⟨fun hv => (hp.2.mpr (opposite_digits_of_values hv)).toSeriesSymmetricAt,
    SeriesSymmetricAt.oppositeValues⟩

theorem opposite_values_iff (hn : h ≠ 0) : OppositeValues h ↔ SeriesSymmetry h := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_opposite_values_iff hn)
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨N+M,fun p _ hp => (hM p (by omega)).mp (hN p (by omega))⟩
  · rintro ⟨N,hN⟩
    exact ⟨N,fun p _ hp => (hN p hp).oppositeValues⟩

end Intersective
