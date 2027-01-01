import Intersective.PrimeApprox
import Intersective.PrimeDivisorsSum

/-! # Section 10.1. The major arcs q(1+H|η|) ≤ V² -/

noncomputable section
open Filter Real Finset
namespace Intersective.Shifted

theorem card_bound {H : ℝ} (hH : 0 < H) :
    ((sq ⌊limit H⌋₊).card:ℝ) ≤ limit H := by
  have h := card_filter_le (Icc 1 ⌊limit H⌋₊) Squarefree
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (limit_pos hH).le)

theorem sized {H : ℝ} (hH : 0 < H) {d : ℕ} (hd : d ∈ sq ⌊limit H⌋₊) :
    (d:ℝ) ≤ limit H :=
  (Nat.cast_le.mpr (mem_sq.mp hd).1.2).trans (Nat.floor_le (limit_pos hH).le)

theorem major_range :
    ∀ᶠ N : ℕ in atTop, ∀ q d : ℕ, 0 < q → d ∈ sq ⌊limit (height N)⌋₊ →
      ∀ η : ℝ, (q:ℝ) * (1 + height N * |η|) ≤ limit (height N) ^ 2 →
      (d:ℝ) * q ≤ (N:ℝ)^(2/3 : ℝ) ∧ |η| ≤ (N:ℝ)^(-(1/2 : ℝ)) ∧
      √((q:ℝ) * (1 + height N * |η|)) ≤ limit (height N) := by
  filter_upwards [height_lower (by norm_num : (0:ℝ) < 3/10),height_le,
    height_tendsto.eventually_ge_atTop 1] with N hN hu hh q d hq hd η hη
  let H := height N
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one hh
  have hn : (1:ℝ) ≤ N := hh.trans hu
  have hn0 : (0:ℝ) < N := by linarith
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (mem_sq.mp hd).1.1
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hV := sized hH hd
  have ht : 0 ≤ height N * |η| := mul_nonneg hH.le (abs_nonneg _)
  refine ⟨?_,?_,?_⟩
  · have hqV : (q:ℝ) ≤ limit H ^ 2 :=
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right ht)).trans hη
    refine (mul_le_mul hV hqV (by positivity) (limit_pos hH).le).trans ?_
    rw [← pow_succ',limit_pow hH.le]
    exact (Real.rpow_le_rpow hH.le hu (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  · have e : H * |η| ≤ limit H ^ 2 :=
      (le_add_of_nonneg_left zero_le_one).trans
        ((le_mul_of_one_le_left (by linarith : 0 ≤ 1 + height N * |η|) hq').trans hη)
    rw [limit_pow hH.le] at e
    apply (le_div_iff₀' hH).mpr e |>.trans
    rw [← Real.rpow_sub_one hH.ne']
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hN (by norm_num : (2:ℕ)/ (7:ℝ)-1 ≤ 0)).trans ?_
    rw [← Real.rpow_mul hn0.le]
    norm_num
  · exact Real.sqrt_le_iff.mpr ⟨(limit_pos hH).le,hη⟩

def MajorEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (a : ℤ) (q : ℕ) (η : ℝ),
    0 < q → a.natAbs.Coprime q →
    (q:ℝ) * (1 + height N * |η|) ≤ limit (height N) ^ 2 →
    ‖B ⌊limit (height N)⌋₊ N (height N) (a/(q:ℝ)+η) -
      C ⌊limit (height N)⌋₊ a q * integral (height N) η‖ ≤
      height N ^ (1/2+ε) * limit (height N) ^ 2

theorem major_estimate (hc : SmoothedCharacter) : MajorEstimate := by
  intro ε he
  filter_upwards [reduction hc he, major_range, height_tendsto.eventually_gt_atTop 0]
    with N hr h hH a q η hq ha hη
  rw [B_divisors, C_divisors _ a hq, sum_mul, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let H := height N
  refine (sum_le_card_nsmul _ _ (H^(1/2+ε) * limit H) (fun d hd => ?_)).trans ?_
  · obtain ⟨hM,hη',hs⟩ := h q d hq hd η hη
    exact (hr a q d q η hq (mem_sq.mp hd).2 hq (Nat.lcm_dvd_mul d q) hM hη').trans
      (mul_le_mul_of_nonneg_left hs (by positivity))
  · rw [nsmul_eq_mul]
    have hv : 0 < H := hH
    have hV := limit_pos hv
    exact (mul_le_mul_of_nonneg_right (card_bound hH) (by positivity)).trans_eq (by dsimp [H]; ring)

end Intersective.Shifted
