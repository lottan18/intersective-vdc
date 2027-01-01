import Intersective.PairedPositive

/-! # The local truncation error in Section 7

At ρ = σ/2 only the difference S₁ − S₀ carries a growing weight.
For large primes the complete-sum estimate for S₀ and the curve
estimate for S₁ absorb that weight.
-/
noncomputable section
open Polynomial Finset Real
namespace Intersective.Paired

variable {h : ℤ[X]} {F : Family} {p : ℕ} [hp : Fact p.Prime]

theorem norm_S (h : ℤ[X]) (F : Family) (p : ℕ) [Fact p.Prime] (a m j : ℕ) :
    ‖S h F p a m j‖ ≤ (p:ℝ)^m := by
  have hpos : (0:ℝ) < Fintype.card (F p j).ι := by exact_mod_cast Fintype.card_pos
  rw [S, norm_div, Complex.norm_natCast, div_le_iff₀ hpos, mul_comm]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  unfold quasiT
  refine (norm_sum_le _ _).trans ?_
  simp [AddChar.norm_apply, ZMod.card]

theorem S_zero (g : Growth h.natDegree F) (a m : ℕ) :
    S h F p a m 0 = completeSum (h.map (algebraMap ℤ ℤ_[p])) a m := by
  have he (i : (F p 0).ι) :
      quasiT h ((F p 0).r i) (p ^ (F p 0).f i) a (p^m) =
      completeSum (h.map (algebraMap ℤ ℤ_[p])) a m := by
    rw [(g.zero p hp.out i).1, (g.zero p hp.out i).2, pow_zero]
    simp [quasiT, completeSum, Polynomial.map_map, aeval_def, eval_map,
      show (PadicInt.toZModPow (p:=p) m).comp (Int.castRingHom ℤ_[p]) =
        Int.castRingHom (ZMod (p^m)) from Subsingleton.elim _ _]
  have hn : (Fintype.card (F p 0).ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [S, he, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]

theorem norm_S_zero {A : ℝ} (hk : 2 ≤ h.natDegree) (ha : 0 < h.leadingCoeff)
    (g : Growth h.natDegree F) (cn : ChenNechaev h.natDegree A)
    {a m : ℕ} (hm : 0 < m) (hc : a.Coprime (p^m)) (hl : h.leadingCoeff.natAbs < p) :
    ‖S h F p a m 0‖ ≤ A * (p:ℝ)^((m:ℝ) * (1-1/(h.natDegree:ℝ))) := by
  rw [S_zero g]
  refine cn _ (padicUnit_of_coprime hm hc) _ hm _ natDegree_map_le ⟨h.natDegree, by omega, ?_⟩
  rw [coeff_map, coeff_natDegree, algebraMap_int_eq]
  by_contra hu
  have hd := (PadicInt.norm_int_lt_one_iff_dvd (p:=p) _).mp (PadicInt.not_isUnit_iff.mp hu)
  have hn := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hn
  exact (not_le.mpr hl) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha.ne') hn)


private theorem large_diff {A σ : ℝ} {k m : ℕ} {z w : ℂ} (hk : 2 ≤ k) (hA : 0 ≤ A)
    (hm : 0 < m) (hu : σ ≤ 1/(4*(k:ℝ)))
    (hz : ‖z‖ ≤ A * (p:ℝ)^((m:ℝ) * (1-1/(k:ℝ))))
    (hw : ‖w‖ ≤ (12*(k:ℝ)^2 / √p) * (p:ℝ)^m) :
    (p:ℝ)^(σ/2) * ‖w - z‖ ≤ (12*(k:ℝ)^2+A) * (p:ℝ)^m := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hk2 : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h1 : σ/2 ≤ 1/2 := by
    have := hu.trans (one_div_le_one_div_of_le (by norm_num) (by linarith : (1:ℝ) ≤ 4*k))
    linarith
  have h2 : σ/2 ≤ 1/(k:ℝ) := by
    have ht := hu.trans (one_div_le_one_div_of_le (by linarith) (by linarith : (k:ℝ) ≤ 4*k))
    linarith [show 0 ≤ 1/(k:ℝ) by positivity]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le w z).trans (add_le_add hw hz))
    (by positivity : 0 ≤ (p:ℝ)^(σ/2))).trans ?_
  rw [mul_add, add_mul]
  apply add_le_add
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hle : (p:ℝ)^(σ/2) ≤ √p := by
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_le hp1 h1
    exact (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 12*(k:ℝ)^2 / √p)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  · rw [mul_left_comm, ← rpow_add hp0, ← rpow_natCast]
    apply mul_le_mul_of_nonneg_left _ hA
    apply rpow_le_rpow_of_exponent_le hp1
    nlinarith only [h2, mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ 1/(k:ℝ))]

theorem first_diff {B : Finset ℕ} {A σ : ℝ} (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) (g : Growth h.natDegree F)
    (hA : 0 ≤ A) (cn : ChenNechaev h.natDegree A) (loc : LocalEstimates h F B A)
    (hs : 0 ≤ σ) (hu : σ ≤ 1/(4*(h.natDegree:ℝ))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : ℕ) [Fact p.Prime] (a m : ℕ), 0 < m → a.Coprime (p^m) →
      (p:ℝ)^(σ/2) * ‖S h F p a m 1 - S h F p a m 0‖ ≤ D * (p:ℝ)^m := by
  obtain ⟨M,hM⟩ := loc.first
  let Y := max M h.leadingCoeff.natAbs
  refine ⟨max (12*(h.natDegree:ℝ)^2 + A) ((Y:ℝ)^(σ/2) * 2), by positivity, ?_⟩
  intro p hp a m hm hc
  rcases lt_or_ge Y p with hlarge|hsmall
  · obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hlarge
    exact (large_diff hk hA hm hu (norm_S_zero hk ha g cn hm hc h₂) (hM p a m hm hc h₁)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [mul_assoc, two_mul]
    exact mul_le_mul (rpow_le_rpow (by positivity) (Nat.cast_le.mpr hsmall) (by positivity))
      ((norm_sub_le _ _).trans (add_le_add (norm_S _ _ _ _ _ _) (norm_S _ _ _ _ _ _)))
      (norm_nonneg _) (by positivity)


/-- Stability beyond m+1, independently of which case gave the column. -/
theorem stable {B : Finset ℕ} {A : ℝ} (loc : LocalEstimates h F B A)
    {a m : ℕ} (hm : 0 < m) (hc : a.Coprime (p^m)) :
    ∀ j, m ≤ j → S h F p a m (j+1) = (p:ℂ)^m := by
  intro j hj
  by_cases hb : p ∈ B
  · obtain ⟨J,hJ,H⟩ := loc.bad p a m hm hc hb
    exact H.stable j (hJ.trans hj)
  obtain ⟨J,hJ,hst,_⟩ := loc.good p a m hm hc hb
  exact hst j (hJ.trans hj)

private theorem tail_term {σ : ℝ} (hs : 0 ≤ σ) {U : ℕ → ℂ} {m : ℕ}
    (hn : ∀ j, ‖U j‖ ≤ (p:ℝ)^m) (j : ℕ) :
    (p:ℝ)^((↑(j+2:ℕ):ℝ) * (σ/2)) * b σ (p^(j+2)) *
      ‖CompleteProduct.diff U (j+2)‖ ≤ 2*(p:ℝ)^m := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rw [b_succ hp.out, ← rpow_add hp0, CompleteProduct.diff]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · apply rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.out.one_le)
    push_cast
    nlinarith [mul_nonneg hs (Nat.cast_nonneg (α:=ℝ) j)]
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hn _) (hn _))

theorem local_error {ι : Type*} (P : ι → ℕ) (R : ι → ℕ → ℂ) (i : ι)
    {K m : ℕ} {σ D : ℝ} (hprime : (P i).Prime) (hK : m+1 ≤ K)
    (hs : 0 ≤ σ) (hD : 0 ≤ D) (hn : ∀ j, ‖R i j‖ ≤ (P i:ℝ)^m)
    (hst : ∀ j, m ≤ j → R i (j+1) = (P i:ℂ)^m)
    (hd : (P i:ℝ)^(σ/2) * ‖R i 1 - R i 0‖ ≤ D * (P i:ℝ)^m) :
    CompleteProduct.localError P R (b σ) K (σ/2) i ≤
      (D+2)*((m:ℝ)+1)*(P i:ℝ)^m := by
  let E (j : ℕ) := (P i:ℝ)^((j:ℝ)*(σ/2)) * b σ (P i^j) * ‖CompleteProduct.diff (R i) j‖
  have hz (j : ℕ) (hj : j ∉ range (m+2)) : E j = 0 := by
    rw [mem_range] at hj
    match j with
    | 0 => omega
    | 1 => omega
    | j+2 =>
      unfold E
      rw [CompleteProduct.diff, hst (j+1) (by omega), hst j (by omega), sub_self,
        norm_zero, mul_zero]
  have h0 : E 0 ≤ (P i:ℝ)^m := by simpa [E, CompleteProduct.diff] using hn 0
  have h1 : E 1 ≤ D * (P i:ℝ)^m := by
    simpa [E, b_pow hprime, CompleteProduct.diff] using hd
  have ht : ∑ j ∈ range m, E (j+1+1) ≤ (m:ℝ) * (2*(P i:ℝ)^m) := by
    let : Fact (P i).Prime := ⟨hprime⟩
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_le_sum (s:=range m) (f:=fun j => E (j+1+1))
        (g:=fun _ => 2*(P i:ℝ)^m) (fun j _ => tail_term hs hn j))
  change (∑ j : Fin (K+1), E j.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range E,
    ← sum_subset (range_mono (show m+2 ≤ K+1 by omega)) (fun j _ hj => hz j hj),
    sum_range_succ', sum_range_succ']
  refine (add_le_add (add_le_add ht h1) h0).trans ?_
  have hm : 0 ≤ (D*(m:ℝ)+1)*(P i:ℝ)^m := by positivity
  linarith only [hm]

end Intersective.Paired
