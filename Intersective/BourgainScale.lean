import Intersective.BourgainScaleDefs

/-! # From the critical moment to Bourgain's Weyl inequality

For q ≤ N^(d+1), the logarithm costs at most a constant times N^ε.
The two factors N^ε fit inside the final ε-loss after taking the
d(d+1)-th root. For larger q the last term of the Weyl bound is
already at least one.
-/
noncomputable section
open Polynomial Real Finset
namespace Intersective
namespace Bourgain

private theorem log_cost {d : ℕ} {ε N q : ℝ} (he : 0 < ε)
    (hN : 1 ≤ N) (hq : 0 < q) (hql : q ≤ N^(d+1)) :
    1 + log q ≤ (3 + ((d:ℝ)+1)/ε) * N^ε := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hmul : log q ≤ ((d:ℝ)+1) * (N^ε/ε) := by
    refine (log_le_log hq hql).trans ?_
    rw [log_pow, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (log_le_rpow_div hn.le he) (by positivity)
  have hone := one_le_rpow hN he.le
  linarith [show ((d:ℝ)+1) * (N^ε/ε) = ((d:ℝ)+1)/ε * N^ε by ring]

private theorem product_cost {d : ℕ} (hd : 1 ≤ d) {D N q : ℝ}
    (hD : 0 < D) (hN : 1 ≤ N) (hq : 0 < q) :
    (D * N^d / q + 1) * (N + q) ≤ (D + 1) * (N^(d+1)/q + N^d + q) := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hpow : N ≤ N^d := by simpa using pow_le_pow_right₀ hN hd
  calc
    _ = D * (N^(d+1)/q + N^d) + (N + q) := by rw [pow_succ]; field_simp
    _ ≤ D * (N^(d+1)/q + N^d + q) + (N^(d+1)/q + N^d + q) := by
      have hnon : 0 ≤ N^(d+1)/q := by positivity
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq.le) hD.le)
        (by linarith)
    _ = _ := by ring

theorem cost {d : ℕ} (hd : 1 ≤ d) {ε D N q : ℝ} (he : 0 < ε)
    (hD : 0 < D) (hN : 1 ≤ N) (hq : 0 < q) (hql : q ≤ N^(d+1)) :
    N + 2 * ((D * N^d / q + 1) * (3*N + q*(1 + log q))) ≤
      ((1 + 2*(D+1)) * (3 + ((d:ℝ)+1)/ε)) * N^ε *
        (N^(d+1) * (1/q + 1/N + q/N^(d+1))) := by
  let T := (3 + ((d:ℝ)+1)/ε) * N^ε
  let W := N^(d+1)/q + N^d + q
  have hn : 0 < N := zero_lt_one.trans_le hN
  have ht : 3 ≤ T := by
    exact (show 3 ≤ 3 + ((d:ℝ)+1)/ε from le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_rpow hN he.le))
  have ht' : 0 < T := by linarith
  have hw : N ≤ W := by
    have hpow : N ≤ N^d := by simpa using pow_le_pow_right₀ hN hd
    exact hpow.trans ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right hq.le))
  have htw : N ≤ T * W := hw.trans (le_mul_of_one_le_left (hn.le.trans hw) (by linarith))
  have hsum : 3*N + q*(1 + log q) ≤ T * (N + q) := by
    rw [mul_add T N, mul_comm T q]
    exact add_le_add (mul_le_mul_of_nonneg_right ht hn.le)
      (mul_le_mul_of_nonneg_left (log_cost he hN hq hql) hq.le)
  have hmul : (D * N^d / q + 1) * (3*N + q*(1 + log q)) ≤ T * ((D+1)*W) := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ D * N^d / q + 1)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (product_cost hd hD hN hq) ht'.le
  have hw' : N^(d+1) * (1/q + 1/N + q/N^(d+1)) = W := by
    unfold W
    rw [pow_succ]
    field_simp
  rw [hw']
  refine (add_le_add htw (mul_le_mul_of_nonneg_left hmul (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  unfold T
  ring

private theorem exponent {d : ℕ} (hd : 1 ≤ d) {N ε : ℝ} (hN : 1 ≤ N) (he : 0 < ε) :
    N^((d:ℝ)^2+ε) * N^ε * N^(d+1) ≤ N * (N^(1+ε))^(d*(d+1)) := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hd2 : 2 ≤ (d:ℝ)*((d:ℝ)+1) := by
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    nlinarith
  rw [← rpow_add hn, ← rpow_natCast _ (d+1), ← rpow_add hn,
    ← rpow_mul_natCast hn.le]
  -- Combine the extra factor N on the right with the power beside it.
  conv_rhs => lhs; rw [← rpow_one N]
  rw [← rpow_add hn]
  apply rpow_le_rpow_of_exponent_le hN
  push_cast
  linarith [mul_le_mul_of_nonneg_right hd2 he.le]

theorem rooted {d : ℕ} (hd : 1 ≤ d) {ε C N R S : ℝ} (he : 0 < ε) (hC : 1 ≤ C)
    (hN : 1 ≤ N) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (h : N * S^(d*(d+1)) ≤ C * (N^((d:ℝ)^2+ε) * N^ε * N^(d+1)) * R) :
    S ≤ C * N^(1+ε) * R^(1/((d:ℝ)*((d:ℝ)+1))) := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hK : 0 < d*(d+1) := by positivity
  apply (pow_le_pow_iff_left₀ hS (by positivity) hK.ne').mp
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_pow, mul_pow, one_div, show (d:ℝ)*((d:ℝ)+1) = ((d*(d+1):ℕ):ℝ) by push_cast; rfl,
    rpow_inv_natCast_pow hR hK.ne']
  refine h.trans ?_
  have hC' : C ≤ C^(d*(d+1)) := by simpa using pow_le_pow_right₀ hC hK
  have hprod := mul_le_mul hC' (exponent hd hN he) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_right hprod hR).trans_eq (by ring)

end Bourgain

theorem bourgain_of_raw {d : ℕ} (hd : 1 ≤ d) (hraw : BourgainRaw d) :
    BourgainWeyl (d+1) := by
  intro ε he
  obtain ⟨A,D,hA,hD,hraw'⟩ := hraw ε he
  let L := (1 + 2*(D+1)) * (3 + ((d:ℝ)+1)/ε)
  let C := max 1 (A * L)
  have hC : 1 ≤ C := le_max_left _ _
  have hc : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C,hc,?_⟩
  intro P hP p q hq hcop hap N hN
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  let R := 1/(q:ℝ) + 1/(N:ℝ) + (q:ℝ)/(N:ℝ)^(d+1)
  have hR : 0 < R := by unfold R; positivity
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_comm ((d:ℝ)+1)]
  rcases le_or_gt (q:ℝ) ((N:ℝ)^(d+1)) with hqN | hqN
  · apply Bourgain.rooted hd he hC hn hR.le (norm_nonneg _)
    refine (hraw' P hP p q hq hcop hap N hN).trans ?_
    have hcost := Bourgain.cost hd he hD hn hq0 hqN
    refine (mul_le_mul_of_nonneg_left hcost
      (by positivity : 0 ≤ A * (N:ℝ)^((d:ℝ)^2 + ε))).trans ?_
    calc
      _ = (A * L) * ((N:ℝ)^((d:ℝ)^2+ε) * (N:ℝ)^ε * (N:ℝ)^(d+1)) * R := by
        unfold L R
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right 1 _) (by positivity)) hR.le
  · have hlarge : 1 ≤ R := by
      exact ((one_le_div (by positivity)).mpr hqN.le).trans (le_add_of_nonneg_left
        (by positivity))
    have htriv : ‖∑ j ∈ range N, quasiPhase (P.eval (j:ℝ))‖ ≤ (N:ℝ) :=
      (norm_sum_le _ _).trans (by simp)
    have hpow : (N:ℝ) ≤ (N:ℝ)^(1+ε) := by
      simpa using rpow_le_rpow_of_exponent_le hn (show 1 ≤ 1+ε by linarith)
    exact (htriv.trans hpow).trans
      ((le_mul_of_one_le_left (by positivity) hC).trans
        (le_mul_of_one_le_right (by positivity) (one_le_rpow hlarge (by positivity))))

end Intersective
