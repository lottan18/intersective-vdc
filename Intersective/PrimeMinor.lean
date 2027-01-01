import Intersective.PrimeMinorRange

/-! # Section 10.1. The minor arcs

The main terms are bounded separately for the approximations to dθ.
Their sum costs H/V up to subpower factors. The residue class errors cost
H^(3/4) V^(3/4) up to the same factors.
-/

noncomputable section
open Filter Real Finset
namespace Intersective.Shifted

private theorem root_bound {N d : ℕ} (hd : 0 < d) :
    √(3 * √((N:ℝ)/d)) ≤ 2 * (N:ℝ)^(1/4:ℝ) * (d:ℝ)^(-(1/4:ℝ)) := by
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((N:ℝ)/d), Real.sqrt_eq_rpow (((N:ℝ)/d)^(1/2:ℝ)),
    ← Real.rpow_mul (by positivity)]
  rw [show (1/2)*(1/2:ℝ) = 1/4 by norm_num, Real.div_rpow (by positivity) (by positivity),
    Real.rpow_neg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (show √3 ≤ 2 by norm_num [Real.sqrt_le_iff])
    (by positivity)).trans_eq ?_
  ring

theorem minor_term (hc : SmoothedCharacter) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ θ : ℝ, ¬Major (height N) θ →
      ∀ d ∈ sq ⌊limit (height N)⌋₊,
      ‖part N (height N) θ d‖ ≤
        2 * height N^ε * height N / limit (height N)^2 +
        (height N^(1/2+ε) * (2 * (N:ℝ)^(1/4:ℝ))) * (d:ℝ)^(-(1/4:ℝ)) := by
  filter_upwards [reduction hc he, minor_range, principal_divisor_estimate he, height_le,
    height_tendsto.eventually_gt_atTop 0, eventually_ge_atTop 1]
    with N hr hm hp hu hH hN θ hθ d hd
  have hd' : 0 < d := (mem_sq.mp hd).1.1
  have hf := (mem_sq.mp hd).2
  obtain ⟨hdN,hdM⟩ := hm d hd
  obtain ⟨a,q,r,hq,ha,hr0,hlcm,hM,hη,hcst⟩ := scaled_approx hN hd' hdN hH hu θ
  let η := θ - a/(q:ℝ)
  have hqN : (q:ℝ) ≤ N := by
    have hl : (q:ℝ) ≤ (d.lcm q:ℕ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos hd' hq) (Nat.dvd_lcm_right d q)
    have hmr : ((d.lcm q:ℕ):ℝ) ≤ (d:ℝ)*r := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hd' hr0) hlcm
    exact (hl.trans hmr).trans (hM.trans (hdM.trans (Real.rpow_le_self_of_one_le
      (by exact_mod_cast hN) (by norm_num))))
  have he' := hr a q d r η hq hf hr0 hlcm (hM.trans hdM) hη
  rw [show a/(q:ℝ)+η = θ by unfold η; ring] at he'
  refine (norm_le_norm_sub_add _ (principal a q d * integral (height N) η)).trans ?_
  rw [add_comm]
  refine add_le_add ?_ (he'.trans ?_)
  · have hη' : limit (height N)^2 ≤ (q:ℝ) * (1 + height N * |η|) :=
      le_of_not_ge (fun hh => hθ ⟨a,q,hq,ha,hh⟩)
    rw [norm_mul]
    refine (mul_le_mul (hp a q d hq ha hf (by exact_mod_cast hdN) hqN) (integral_bound hH.le η)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [div_mul_div_comm, show height N^ε * (2 * height N) = 2 * height N^ε * height N by ring]
    have hv := limit_pos hH
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hη'
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hcst).trans (root_bound hd')) (by positivity)

private theorem balance {N H ε : ℝ} (hH : 1 ≤ H) (hN : 0 ≤ N)
    (hu : N ≤ H^(1+ε)) (he : 0 < ε) :
    limit H * (2 * H^ε * H / limit H^2) +
      (H^(1/2+ε) * (2 * N^(1/4:ℝ))) * (4/3 * limit H^(3/4:ℝ)) ≤
    5 * H^(6/7+2*ε) := by
  have hp : 0 < H := by linarith
  have hv := limit_pos hp
  have h1 : limit H * (2 * H^ε * H / limit H^2) ≤ 2 * H^(6/7+2*ε) := by
    calc
      _ = 2 * (H^ε * H / limit H) := by field_simp
      _ = 2 * H^(ε+1-1/7) := by rw [Real.rpow_sub hp, Real.rpow_add hp,Real.rpow_one,limit]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
        (by norm_num)
  have h2 : H^(1/2+ε) * (2 * N^(1/4:ℝ)) * (4/3 * limit H^(3/4:ℝ)) ≤
      (8/3) * H^(6/7+2*ε) := by
    calc
      _ = (8/3:ℝ) * (H^(1/2+ε) * N^(1/4:ℝ) * limit H^(3/4:ℝ)) := by ring
      _ ≤ (8/3:ℝ) * (H^(1/2+ε) * (H^(1+ε))^(1/4:ℝ) * limit H^(3/4:ℝ)) := by
        unfold limit
        gcongr
      _ ≤ _ := by
        unfold limit
        rw [← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le,← Real.rpow_add hp, ← Real.rpow_add hp]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
          (by norm_num)
  linarith [Real.rpow_pos_of_pos hp (6/7+2*ε)]

def MinorEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ θ : ℝ, ¬Major (height N) θ →
    ‖B ⌊limit (height N)⌋₊ N (height N) θ‖ ≤ height N^(6/7+ε)

theorem minor_estimate (hc : SmoothedCharacter) : MinorEstimate := by
  intro ε he
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [minor_term hc hd, height_upper hd, height_tendsto.eventually_ge_atTop 1,
    height_tendsto.eventually (absorb (by unfold δ; linarith : 6/7+2*δ < 6/7+ε) 5)]
    with N hm hu hH ha θ hθ
  have hp := zero_lt_one.trans_le hH
  have hv := limit_pos hp
  rw [B_divisors]
  refine (norm_sum_le _ _).trans ((sum_le_sum (hm θ hθ)).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  refine le_trans ?_ ((balance hH (Nat.cast_nonneg _) hu hd).trans ha)
  exact add_le_add (mul_le_mul_of_nonneg_right (card_bound hp) (by positivity))
    (mul_le_mul_of_nonneg_left (sum_quarter_limit hp) (by positivity))

end Intersective.Shifted
