import Mathlib.Analysis.Real.Pi.Bounds
import Intersective.PowerCircle
import Intersective.PrimeSums
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Sections 5 and 7. Products over distinct prime factors.
Angles are added before reducing modulo 2π. This avoids any choice of
a branch for the argument of a product. -/
noncomputable section
open Real Finset
namespace Intersective

lemma quarter_trig {θ : ℝ} (hθ : |θ| ≤ π/4) : |sin θ| ≤ cos θ := by
  have hcos : cos (π/4) ≤ cos θ := by
    rw [← cos_abs θ]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hθ
  rw [cos_pi_div_four, ← sin_pi_div_four] at hcos
  have h := abs_le.mp hθ
  rw [abs_le]
  constructor
  · rw [neg_le, ← sin_neg]
    exact (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
      (by linarith)).trans hcos
  · exact (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
      h.2).trans hcos

theorem product_in_quarter {α : Type*} (s : Finset α) (z : α → ℂ)
    (h : (∑ i ∈ s, |(z i).arg|) ≤ π/4) : (∏ i ∈ s, z i) ∈ quarterSector := by
  let θ := ∑ i ∈ s, (z i).arg
  let M := ∏ i ∈ s, ‖z i‖
  have hθ : |θ| ≤ π/4 := (abs_sum_le_sum_abs _ _).trans h
  have hM : 0 ≤ M := prod_nonneg fun i _ => norm_nonneg _
  have he : ∏ i ∈ s, z i = (M:ℂ) * Complex.exp ((θ:ℂ) * Complex.I) := by
    unfold M θ
    rw [Complex.ofReal_prod, Complex.ofReal_sum, sum_mul, Complex.exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (Complex.norm_mul_exp_arg_mul_I _).symm
  rw [he]
  change |(_ * _ : ℂ).im| ≤ (_ * _ : ℂ).re
  rw [Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left (quarter_trig hθ) hM

lemma quarter_div {z : ℂ} (hz : z ∈ quarterSector) {q : ℕ} (hq : 0 < q) :
    z / q ∈ quarterSector := by
  change |z.im| ≤ z.re at hz
  change |(z / (q:ℂ)).im| ≤ (z / (q:ℂ)).re
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.div_ofReal_re,
    abs_div, abs_of_pos (show (0:ℝ) < q from Nat.cast_pos.mpr hq)]
  exact div_le_div_of_nonneg_right hz (by positivity)

/-- In Section 7, the positive factors contribute zero angle.
Only the finitely many bad primes remain. -/
theorem power_product_sector {q : ℕ} (B : Finset ℕ) (z : ℕ → ℂ)
    {A σ k : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ)
    (hgood : ∀ p ∈ q.primeFactors, p ∉ B → ∃ t : ℝ, 0 < t ∧ z p = t)
    (hbad : ∀ p ∈ q.primeFactors, p ∈ B →
      |(z p).arg| ≤ A * σ * (log p * (p : ℝ) ^ (σ - 1/k)))
    (hsmall : A * σ * badSum B k σ ≤ 1/2) :
    (∏ p ∈ q.primeFactors, z p) ∈ quarterSector := by
  apply product_in_quarter
  have eq : (∑ p ∈ q.primeFactors, |(z p).arg|) =
      ∑ p ∈ q.primeFactors ∩ B, |(z p).arg| := by
    symm
    refine sum_subset inter_subset_left fun p hp hpb => ?_
    obtain ⟨t,ht,he⟩ := hgood p hp (fun hm => hpb (mem_inter.mpr ⟨hp,hm⟩))
    rw [he, Complex.arg_ofReal_of_nonneg ht.le, abs_zero]
  rw [eq]
  refine le_trans ?_ (hsmall.trans (by linarith [pi_gt_three]))
  unfold badSum
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (inter_subset_right (s₁ := q.primeFactors) (s₂ := B)) ?_)
  · exact sum_le_sum fun p hm => hbad p (mem_inter.mp hm).1 (mem_inter.mp hm).2
  · exact fun p _ _ => mul_nonneg (by positivity)
      (mul_nonneg (log_natCast_nonneg p) (by positivity))

/-- The leading coefficient in each translated polynomial gives
p^m ∣ a_k p^(kJ), hence q ∣ a_k (∏ p^J)^k. -/
theorem leading_product_dvd {q a k : ℕ} (hq : 0 < q) (J : ℕ → ℕ)
    (h : ∀ p ∈ q.primeFactors, p ^ q.factorization p ∣ a * p ^ (k * J p)) :
    q ∣ a * (∏ p ∈ q.primeFactors, p ^ J p)^k := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p m hp hm
  by_cases h0 : m = 0
  · simp [h0]
  have hd : p ∣ q := (dvd_pow (dvd_refl _) h0).trans hm
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hd,hq.ne'⟩
  refine (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hq.ne').mp hm)).trans
    ((h p hmem).trans (mul_dvd_mul_left _ ?_))
  rw [Nat.mul_comm, pow_mul]
  exact pow_dvd_pow_of_dvd (dvd_prod_of_mem _ hmem) _

lemma log_product_powers (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) (J : ℕ → ℕ) :
    log ((∏ p ∈ s, p ^ J p : ℕ) : ℝ) = ∑ p ∈ s, (J p:ℝ) * log p := by
  push_cast
  rw [log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hs p hp).ne'))]
  simp only [log_pow]

lemma log_factorization {q : ℕ} (hq : 0 < q) :
    (∑ p ∈ q.primeFactors, (q.factorization p:ℝ) * log p) = log q := by
  rw [← log_product_powers _ (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos),
    ← Nat.prod_primeFactors_pow_factorization hq.ne']

end Intersective
