import Intersective.QuasiGlobal
import Intersective.QuasiLocal

/-! Section 5. Choosing c₀ once, then taking N sufficiently large.
The conditions are uniform in the denominators q ≤ N. -/
open Real Filter Finset
noncomputable section
namespace Intersective

def quasiQ (k L : ℝ) := exp (L ^ (1 / (k-1)))

structure QuasiRange (k : ℕ) (C c₀ L b : ℝ) : Prop where
  hk : 2 ≤ k
  hC : 0 ≤ C
  hb : 0 < b
  hc : 0 < c₀
  hu : c₀ ≤ 1 / (4 * (k:ℝ))
  hL : 2 ≤ L
  hQ : 2 ≤ log (quasiQ k L)
  hQL : log (quasiQ k L) ≤ L
  disk : quasiA k C * c₀ * (4 * k) ≤ 1/2
  angle : 2 * quasiA k C * chebConstant * c₀ ≤ π/4
  absorb : 2 * k * (quasiA k C * chebConstant) ≤ log (quasiQ k L) ^ (1 / (k:ℝ))
  trim : 2 * quasiA k C * (8 + 18) ≤ b * c₀ / 2 * log L

theorem choose_quasi_range {k : ℕ} (hk : 2 ≤ k) {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ N : ℕ in atTop, QuasiRange k C c₀ (log N) b := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  let A := quasiA k C
  have hA : 0 ≤ A := quasiA_nonneg hk2 hC
  have hcst := chebConstant_pos
  let c₀ := min (1 / (4 * (k:ℝ)))
    (min ((1/2) / ((A+1)*(4*k))) ((π/4)/(2*(A+1)*chebConstant)))
  have hc : 0 < c₀ := by unfold c₀; positivity
  have hu : c₀ ≤ 1/(4*(k:ℝ)) := min_le_left _ _
  have hd : A * c₀ * (4*k) ≤ 1/2 := by
    have hh : c₀ ≤ (1/2) / ((A+1)*(4*k)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at hh
    nlinarith [mul_pos hc hk0]
  have ha : 2*A*chebConstant*c₀ ≤ π/4 := by
    have hh : c₀ ≤ (π/4)/(2*(A+1)*chebConstant) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at hh
    nlinarith [mul_pos hc hcst]
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => log (quasiQ k (log n))) atTop atTop := by
    simp only [quasiQ, log_exp]
    exact (tendsto_rpow_atTop (one_div_pos.mpr (by linarith : 0 < (k:ℝ)-1))).comp hl
  have hr := (tendsto_rpow_atTop (by positivity : (0:ℝ) < 1/k)).comp hq
  refine ⟨c₀,hc,?_⟩
  filter_upwards [hl.eventually_ge_atTop 2, hq.eventually_ge_atTop 2,
    hr.eventually_ge_atTop (2 * k * (A * chebConstant)),
    (tendsto_log_atTop.comp hl).eventually_ge_atTop (2*A*(8+18)/(b*c₀/2))]
    with N hL hQ ht htrim
  refine ⟨hk,hC,hb,hc,hu,hL,hQ,?_,hd,ha,ht,(div_le_iff₀' (by positivity)).mp htrim⟩
  rw [quasiQ,log_exp]
  simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ log N)
    (show 1 / ((k:ℝ)-1) ≤ 1 by rw [div_le_iff₀ (by linarith : 0 < (k:ℝ)-1)]; linarith)

namespace QuasiRange
variable {k : ℕ} {C c₀ L b : ℝ} (H : QuasiRange k C c₀ L b)
include H

theorem sigma : 0 < c₀ / L^(1/(k:ℝ)) ∧ c₀ / L^(1/(k:ℝ)) ≤ c₀ := by
  have hc := H.hc
  have hL := H.hL
  have hl : 0 < L := by linarith
  exact ⟨by positivity,div_le_self hc.le (Real.one_le_rpow (by linarith) (by positivity))⟩

theorem sector {q a : ℕ} (hq : 0 < q) (ha : 0 < a) (hqL : log q ≤ L)
    (J : ℕ → ℕ) (S : ℕ → ℕ → ℂ)
    (hd : ∀ p ∈ q.primeFactors, p ^ q.factorization p ∣ a * p ^ (k * J p))
    (hl : ∀ p ∈ q.primeFactors, QuasiLocal k C p (q.factorization p) (J p) (S p)) :
    let σ := c₀ / L ^ (1/(k:ℝ))
    let Z := (∏ p ∈ q.primeFactors, quasiStar p (J p) (S p) σ) / (q:ℂ)
    ∃ z : ℂ, z ∈ quarterSector ∧ ‖Z-z‖ ≤ a * (quasiQ k L) ^ (-(σ/(2*k))) := by
  let Q := quasiQ k L
  let σ := c₀ / L ^ (1/(k:ℝ))
  let z (p : ℕ) := quasiStar p (J p) (S p) σ
  have hA := quasiA_nonneg (by exact_mod_cast H.hk : 2 ≤ (k:ℝ)) H.hC
  have hu := H.sigma.2.trans H.hu
  have hdisk : quasiA k C * σ * (4 * k) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.sigma.2 hA)
      (by positivity : (0:ℝ) ≤ 4*k)).trans H.disk
  rcases le_total (q:ℝ) Q with hsmall | hlarge
  · have hm := small_denominator hq H.hk hA (le_trans (by norm_num) H.hL) H.hc H.hu
      H.angle rfl H.hQ H.hQL hsmall z (fun p hp => (hl p hp).angle H.sigma.1.le hu hdisk)
    refine ⟨_, quarter_div hm hq, ?_⟩
    dsimp only [z,σ]
    rw [sub_self,norm_zero]
    unfold quasiQ
    positivity
  · refine ⟨0,by simp [quarterSector], ?_⟩
    rw [sub_zero,norm_div,Complex.norm_natCast]
    exact large_denominator hq H.hk ha hA H.hc H.hu (exp_pos _) H.hQ hlarge hqL
      H.absorb J z hd (fun p hp => (hl p hp).relative H.sigma.1.le hu)

end QuasiRange
end Intersective
