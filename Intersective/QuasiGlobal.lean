import Intersective.SectorProduct

/-! Section 5. Passage from the prime-power estimates to the sector
estimate, with the split at q = Q. All logarithms are natural. -/
open Real Finset
noncomputable section
namespace Intersective

def chebConstant := 9 * exp (1/4)
theorem chebConstant_pos : 0 < chebConstant := by unfold chebConstant; positivity

theorem logQ_power {k L : ℝ} (hk : 2 ≤ k) (hL : 0 < L) :
    log (exp (L ^ (1 / (k - 1)))) ^ (1 - 1/k) = L ^ (1/k) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  rw [log_exp, ← Real.rpow_mul hL.le]
  congr 1
  field_simp

/-- Small denominators. The sum of local angle bounds is at most
2 A c₀ times the constant in the prime sum estimate used in Lemma 5.1. -/
theorem small_denominator {q k : ℕ} (hq : 0 < q) (hk : 2 ≤ k)
    {A L c₀ : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L) (hc : 0 < c₀)
    (hcu : c₀ ≤ 1/(4*(k:ℝ))) (hsmall : 2 * A * chebConstant * c₀ ≤ π/4)
    {Q : ℝ} (hQ : Q = exp (L ^ (1 / ((k:ℝ) - 1)))) (hQ2 : 2 ≤ log Q)
    (hQL : log Q ≤ L) (hqQ : (q:ℝ) ≤ Q)
    (z : ℕ → ℂ) (hz : ∀ p ∈ q.primeFactors,
      |(z p).arg| ≤ 2 * (A * (c₀ / L ^ (1/(k:ℝ))) * log p *
        (p:ℝ) ^ (c₀ / L ^ (1/(k:ℝ)) - 1/(k:ℝ)))) :
    (∏ p ∈ q.primeFactors, z p) ∈ quarterSector := by
  let σ := c₀ / L ^ (1/(k:ℝ))
  have hl : 0 < L := by linarith
  have hc1 := (prime_sums hk hQ2 hQL hc.le hcu hq
    (log_le_log (by positivity) hqQ)).1
  apply product_in_quarter
  calc
    _ ≤ (2*A*σ) * ∑ p ∈ q.primeFactors, (p:ℝ)^(σ-1/k) * log p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => (hz p hp).trans_eq ?_
      unfold σ
      ring
    _ ≤ 2*A*σ * (chebConstant * log Q ^ (1 - 1/(k:ℝ))) :=
      mul_le_mul_of_nonneg_left hc1 (by unfold σ; positivity)
    _ = 2*A*chebConstant*c₀ := by
      rw [hQ, logQ_power (by exact_mod_cast hk) hl]
      unfold σ
      field_simp
    _ ≤ _ := hsmall

/-- The product of the positive local main terms p^(m−σJ). -/
theorem product_centres {q : ℕ} (hq : 0 < q) (J : ℕ → ℕ) (σ : ℝ) :
    (∏ p ∈ q.primeFactors, (p:ℝ) ^ ((q.factorization p:ℝ) - σ * J p)) =
      q * exp (-σ * log ((∏ p ∈ q.primeFactors, p ^ J p : ℕ):ℝ)) := by
  have hp (p : ℕ) (hm : p ∈ q.primeFactors) : 0 < p := (Nat.prime_of_mem_primeFactors hm).pos
  let f (p : ℕ) := (q.factorization p:ℝ) * log p - σ * (J p * log (p:ℝ))
  calc
    _ = ∏ p ∈ q.primeFactors, exp (f p) := by
      refine prod_congr rfl fun p hm => ?_
      rw [rpow_def_of_pos (Nat.cast_pos.mpr (hp _ hm))]
      unfold f
      congr 1
      ring
    _ = _ := by
      unfold f
      rw [← Real.exp_sum, sum_sub_distrib, ← mul_sum, log_factorization hq,
        log_product_powers _ hp, sub_eq_add_neg, Real.exp_add, exp_log (by positivity), neg_mul]

lemma norm_from_relative {x : ℂ} {d r : ℝ} (hd : 0 < d) (he : ‖x / (d:ℂ) - 1‖ ≤ r) :
    ‖x‖ ≤ d * exp r := by
  have hle := norm_le_norm_sub_add (x / (d:ℂ)) 1
  rw [norm_one] at hle
  have h := hle.trans ((add_le_add_left he 1).trans (add_one_le_exp r))
  rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, div_le_iff₀' hd] at h

/-- Unnormalized product, using the relative estimate from the prime powers. -/
theorem quasi_product_size {q : ℕ} (hq : 0 < q) (J : ℕ → ℕ) (z : ℕ → ℂ)
    (A σ k : ℝ) (hz : ∀ p ∈ q.primeFactors,
      ‖z p / (((p:ℝ)^((q.factorization p:ℝ)-σ * J p) : ℝ) : ℂ) - 1‖ ≤
        A * σ * log p * (p:ℝ) ^ (σ-1/k)) :
    ‖∏ p ∈ q.primeFactors, z p‖ / q ≤
      exp (-σ * log ((∏ p ∈ q.primeFactors, p ^ J p : ℕ):ℝ) +
        A * σ * ∑ p ∈ q.primeFactors, (p:ℝ) ^ (σ-1/k) * log p) := by
  rw [Complex.norm_prod, div_le_iff₀' (Nat.cast_pos.mpr hq)]
  refine le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp =>
    norm_from_relative (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos) _) (hz p hp))) ?_
  rw [prod_mul_distrib, product_centres hq J σ, ← Real.exp_sum, Real.exp_add, mul_assoc]
  apply le_of_eq
  rw [mul_sum]
  congr 3
  exact sum_congr rfl fun i _ => by ring

/-- For q above the cutoff, the leading coefficient controls the
product of the local centres. -/
lemma leading_log_bound {q a k : ℕ} (hq : 0 < q) (ha : 0 < a) (J : ℕ → ℕ)
    (h : ∀ p ∈ q.primeFactors, p ^ q.factorization p ∣ a * p ^ (k * J p)) :
    log q ≤ log a + (k:ℝ) * log ((∏ p ∈ q.primeFactors, p ^ J p : ℕ):ℝ) := by
  let T := ∏ p ∈ q.primeFactors, p ^ J p
  have ht : 0 < T := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hh := Nat.le_of_dvd (show 0 < a * T ^ k by positivity) (leading_product_dvd hq J h)
  have hl := log_le_log (Nat.cast_pos.mpr hq) (Nat.cast_le (α := ℝ) |>.mpr hh)
  rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow] at hl
  exact hl

lemma absorb_prime_sum {k q : ℕ} {L Q c₀ A : ℝ} (hk : 2 ≤ k) (hq : 0 < q)
    (hA : 0 ≤ A) (hL : log q ≤ L) (hc : 0 < c₀) (hcu : c₀ ≤ 1/(4*(k:ℝ)))
    (hQ : 2 ≤ log Q) (hl : log Q ≤ log q)
    (hlarge : 2 * k * (A * chebConstant) ≤ log Q ^ (1/(k:ℝ))) :
    A * (∑ p ∈ q.primeFactors, (p:ℝ) ^ (c₀ / L ^ (1/(k:ℝ)) - 1/(k:ℝ)) * log p)
    ≤ log q / (2 * (k:ℝ)) := by
  have hq0 : 0 < log (q:ℝ) := by linarith
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine (mul_le_mul_of_nonneg_left
    (prime_sums hk (hQ.trans hl) hL hc.le hcu hq le_rfl).1 hA).trans ?_
  have hlarge' := hlarge.trans
    (Real.rpow_le_rpow (by linarith : 0 ≤ log Q) hl (by positivity))
  change A * (chebConstant * log q ^ (1-1/(k:ℝ))) ≤ _
  rw [rpow_sub hq0, rpow_one, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀
    (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left hlarge' hq0.le using 1
  ring

/-- Large denominators. The normalized product is near zero. -/
theorem large_denominator {q k a : ℕ} (hq : 0 < q) (hk : 2 ≤ k) (ha : 0 < a)
    {A L c₀ Q : ℝ} (hA : 0 ≤ A) (hc : 0 < c₀) (hcu : c₀ ≤ 1/(4*(k:ℝ)))
    (hQ : 0 < Q) (hQ2 : 2 ≤ log Q) (hqQ : Q ≤ (q:ℝ)) (hqL : log q ≤ L)
    (hlarge : 2 * k * (A * chebConstant) ≤ log Q ^ (1/(k:ℝ)))
    (J : ℕ → ℕ) (z : ℕ → ℂ)
    (hd : ∀ p ∈ q.primeFactors, p ^ q.factorization p ∣ a * p ^ (k * J p))
    (hz : ∀ p ∈ q.primeFactors,
      ‖z p / (((p:ℝ)^((q.factorization p:ℝ)-(c₀ / L ^ (1/(k:ℝ))) * J p) : ℝ) : ℂ) - 1‖ ≤
        A * (c₀ / L ^ (1/(k:ℝ))) * log p * (p:ℝ) ^ (c₀ / L ^ (1/(k:ℝ))-1/k)) :
    ‖∏ p ∈ q.primeFactors, z p‖ / q ≤
      (a:ℝ) * Q ^ (-((c₀ / L ^ (1/(k:ℝ))) / (2*k))) := by
  let σ := c₀ / L ^ (1/(k:ℝ))
  let T := ∏ p ∈ q.primeFactors, p ^ J p
  have hlog := log_le_log hQ hqQ
  have hL : 1 ≤ L := by linarith
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hσ : 0 < σ := by
    have : 0 < L := by linarith
    unfold σ
    positivity
  have hu : σ / (k:ℝ) ≤ 1 := by
    have hs : σ ≤ c₀ := div_le_self hc.le (Real.one_le_rpow hL (by positivity))
    have ht : c₀ ≤ 1 := hcu.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    exact (div_le_iff₀ hk0).mpr (by linarith)
  have h1 := leading_log_bound hq ha J hd
  have h2 := absorb_prime_sum hk hq hA hqL hc hcu hQ2 hlog hlarge
  refine (quasi_product_size hq J z A σ k hz).trans ?_
  have he : (a:ℝ) * Q ^ (-(σ / (2*k))) = exp (log a + log Q * (-(σ / (2*k)))) := by
    rw [Real.exp_add, exp_log (by positivity), rpow_def_of_pos hQ]
  rw [he, exp_le_exp]
  let R := ∑ p ∈ q.primeFactors, (p:ℝ) ^ (σ-1/k) * log p
  have h3 : σ * (A * R) ≤ σ / (2*k) * log q := by
    rw [show σ / (2 * k) * log q = σ * (log q / (2*k)) by ring]
    exact mul_le_mul_of_nonneg_left h2 hσ.le
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ σ / (k:ℝ) by positivity)
  have h5 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ σ / (2*k:ℝ) by positivity)
  have h6 := mul_le_mul_of_nonneg_right hu (log_natCast_nonneg a)
  change -σ * log T + A * σ * R ≤ _
  rw [mul_add, ← mul_assoc _ (k:ℝ), div_mul_cancel₀ _ hk0.ne'] at h4
  change σ / (k:ℝ) * log q ≤ σ / k * log a + σ * log T at h4
  have hr : σ/(k:ℝ) = 2 * (σ/(2*k)) := by field_simp
  rw [hr] at h4 h6
  linarith only [h3,h4,h5,h6]

end Intersective
