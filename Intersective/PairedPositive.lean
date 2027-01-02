import Intersective.PairedWeights

/-! # Section 7. Positivity at a good prime

For p below the manuscript threshold, the trivial bound suffices.
Above it we use either a monomial bound or the pair estimate from Appendix E.
The choice of X₀ absorbs the extra fixed factor for the pair estimate.
-/
noncomputable section
open Real Finset
namespace Intersective.Paired

private theorem two_k_sq {k : ℕ} (hk : 2 ≤ k) :
    2 * (k:ℝ)^2 ≤ (2:ℝ)^(2*k-1) := by
  have hb : k ≤ 2^(k-1) := by
    have : k-1 < 2^(k-1) := Nat.lt_two_pow_self
    omega
  have hc : (k:ℝ) ≤ 2^(k-1) := by exact_mod_cast hb
  rw [show 2*k-1 = 1+(k-1)*2 by omega, pow_add, pow_one, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) (by norm_num)

private theorem sqrt_gain {k p : ℕ} {σ : ℝ} (hk : 2 ≤ k)
    (hu : σ ≤ 1/(4*(k:ℝ))) (t : ℕ) (hp : 2^(4*k+4*t) < p) :
    2 * (k:ℝ)^2 * 2^t ≤ (p:ℝ)^(1/2-σ) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have h1 : 4 * (k:ℝ) * σ ≤ 1 := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < 4 * (k:ℝ))).mp hu
  have h2 : σ ≤ 1/4 := hu.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  calc
    _ ≤ (2:ℝ)^(2*k-1) * 2^t := mul_le_mul_of_nonneg_right (two_k_sq hk) (by positivity)
    _ = (2:ℝ)^(((2*k-1+t:ℕ)):ℝ) := by rw [rpow_natCast, pow_add]
    _ ≤ (2:ℝ)^(((4*k+4*t:ℕ):ℝ) * (1/2-σ)) := by
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2*k)]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) t)]
    _ ≤ _ := by
      rw [rpow_natCast_mul (by norm_num)]
      exact rpow_le_rpow (by positivity) (by exact_mod_cast hp.le) (by linarith)

theorem small_prime {p k : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hsmall : p ≤ 2^(4*k)) {σ : ℝ} (hu : σ ≤ 1/(4*(k:ℝ))) :
    (p:ℝ)^σ < 2 := by
  have hk0 : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : p < 2^(4*k) := hsmall.lt_of_ne fun he => by
    rw [he] at hp
    have := hp.eq_one_of_pow
    omega
  calc
    _ ≤ (p:ℝ)^(1/(4*(k:ℝ))) :=
      rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) hu
    _ < ((2:ℝ)^(4*k))^(1/(4*(k:ℝ))) :=
      rpow_lt_rpow (by positivity) (by exact_mod_cast hlt) (by positivity)
    _ = 2 := by
      rw [← rpow_natCast_mul (by norm_num)]
      push_cast
      rw [mul_one_div_cancel (by positivity), rpow_one]

theorem good_correction {k p m : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    {σ : ℝ} (hs : 0 ≤ σ) (hu : σ ≤ 1/(4*(k:ℝ))) {z : ℂ} (hz : ‖z‖ ≤ (p:ℝ)^m)
    (hb : 2^(4*k) < p →
      ‖z‖ ≤ (2*(k:ℝ)^2 / √p) * (p:ℝ)^m ∨
      (2^(4*k+12) < p ∧ ‖z‖ ≤ (12*(k:ℝ)^2 / √p) * (p:ℝ)^m)) :
    ((p:ℝ)^σ - 1) * ‖z‖ < (p:ℝ)^m := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hn := sub_nonneg.mpr (one_le_rpow hp1 hs)
  by_cases hsmall : p ≤ 2^(4*k)
  · refine (mul_le_mul_of_nonneg_left hz hn).trans_lt ?_
    exact mul_lt_of_lt_one_left (by positivity) (by linarith [small_prime hk hp hsmall hu])
  have hb' : ‖z‖ ≤ ((p:ℝ)^(1/2-σ) / √p) * (p:ℝ)^m := by
    rcases hb (lt_of_not_ge hsmall) with h|⟨hl,h⟩
    · have h' := sqrt_gain hk hu 0 (by simpa using lt_of_not_ge hsmall : 2^(4*k+4*0)<p)
      simp only [pow_zero, mul_one] at h'
      exact h.trans (by gcongr)
    · have h' := sqrt_gain hk hu 3 hl
      have hx : 12*(k:ℝ)^2 ≤ (p:ℝ)^(1/2-σ) := by nlinarith [sq_nonneg (k:ℝ)]
      exact h.trans (by gcongr)
  rw [rpow_sub hp0, ← sqrt_eq_rpow, div_right_comm, div_self (sqrt_pos.mpr hp0).ne'] at hb'
  refine (mul_le_mul_of_nonneg_left hb' hn).trans_lt ?_
  rw [← mul_assoc, ← div_eq_mul_one_div]
  exact mul_lt_of_lt_one_left (by positivity)
    ((div_lt_one (by positivity : 0 < (p:ℝ)^σ)).mpr (by linarith))


/-- Take the common truncation index past the last local difference.
The first two terms telescope to U 1, as in (7.5). -/
theorem local_sum {ι : Type*} (P : ι → ℕ) (U : ι → ℕ → ℂ) (i : ι)
    {m K J : ℕ} (hp : (P i).Prime) (hK : J+1 ≤ K)
    (hst : ∀ j, J ≤ j → U i (j+1) = (P i : ℂ)^m) (σ : ℝ) :
    (∑ j : Fin (K+1), CompleteProduct.localTerm P U (b σ) K i j) =
      quasiStar (P i) J (fun j => U i (j+1)) σ := by
  unfold CompleteProduct.localTerm
  rw [Fin.sum_univ_eq_sum_range (fun j => (b σ (P i ^ j) : ℂ) *
    CompleteProduct.diff (U i) j), ← powerStar_eq]
  simp only [b_pow hp]
  symm
  refine sum_subset (range_mono (by omega : J+2 ≤ K+1)) ?_
  intro j _ hj
  rw [mem_range] at hj
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero => omega
    | succ j =>
      rw [CompleteProduct.diff, hst (j+1) (by omega), hst j (by omega), sub_self, mul_zero]

/-- The sole possible exceptional value gives the local factor in (7.3). -/
theorem good_last {p m n : ℕ} {U : ℕ → ℂ} (hp : p.Prime)
    (hst : U (n+1+1) = (p:ℂ)^m)
    (hz : ∀ j, j+1 < n+1 → U (j+1) = 0) (σ : ℝ) :
    quasiStar p (n+1) (fun j => U (j+1)) σ =
      (((p:ℝ)^(-σ * (n+1:ℕ)) : ℝ) : ℂ) *
        ((p:ℂ)^m + (((p:ℝ)^σ - 1 : ℝ) : ℂ) * U (n+1)) := by
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  let D := CompleteProduct.diff (fun j => U (j+1))
  have hD : D n = U (n+1) := by
    cases n with
    | zero => rfl
    | succ n => simp only [D, CompleteProduct.diff, hz n (by omega), sub_zero]
  have h0 (j : ℕ) (hj : j < n) : D j = 0 := by
    cases j with
    | zero => exact hz 0 (by omega)
    | succ j =>
      rw [show D (j+1) = U (j+1+1) - U (j+1) by rfl, hz (j+1) (by omega),
        hz j (by omega), sub_self]
  have hpow : (((p:ℝ)^(-σ*n) : ℝ) : ℂ) =
      (((p:ℝ)^(-σ*(n+1:ℕ)) : ℝ) : ℂ) * (((p:ℝ)^σ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hp0, Nat.cast_add, Nat.cast_one]
    congr 2
    ring
  change (∑ j ∈ range (n+1+1), (((p:ℝ)^(-σ * j) : ℝ) : ℂ) * D j) = _
  rw [sum_range_succ, sum_range_succ,
    sum_eq_zero (fun j hj => by rw [h0 j (mem_range.mp hj), mul_zero]), hD,
    show D (n+1) = U (n+1+1) - U (n+1) by rfl, hst, hpow,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem good_star {k p m : ℕ} {U : ℕ → ℂ} (hk : 2 ≤ k) (hp : p.Prime)
    (hg : Good k p m U) (hn : ∀ j, ‖U j‖ ≤ (p:ℝ)^m) {σ : ℝ}
    (hs : 0 ≤ σ) (hu : σ ≤ 1/(4*(k:ℝ))) :
    ∃ J ≤ m, (∀ j, J ≤ j → U (j+1) = (p:ℂ)^m) ∧
      ∃ t : ℝ, 0 < t ∧ quasiStar p J (fun j => U (j+1)) σ = t := by
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  obtain ⟨J,hJ,hst,hz,hmain⟩ := hg
  refine ⟨J,hJ,hst,?_⟩
  cases J with
  | zero =>
    refine ⟨(p:ℝ)^m, by positivity, ?_⟩
    simp [quasiStar, CompleteProduct.diff, hst 0 le_rfl]
  | succ n =>
    obtain ⟨him,hb⟩ := hmain (Nat.succ_pos _)
    have hlt := good_correction hk hp hs hu (hn (n+1)) hb
    have hn0 := sub_nonneg.mpr
      (one_le_rpow (by exact_mod_cast hp.one_le : (1:ℝ) ≤ p) hs)
    have hre : U (n+1) = ((U (n+1)).re : ℂ) := Complex.ext rfl him
    refine ⟨(p:ℝ)^(-σ * (n+1:ℕ)) *
      ((p:ℝ)^m + ((p:ℝ)^σ-1)*(U (n+1)).re), mul_pos (by positivity) ?_, ?_⟩
    · have hneg : -(U (n+1)).re ≤ ‖U (n+1)‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      linarith only [hlt, mul_le_mul_of_nonneg_left hneg hn0]
    · rw [good_last hp (hst (n+1) le_rfl) hz, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_mul, ← hre]

end Intersective.Paired
