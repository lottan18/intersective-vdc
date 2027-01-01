import Intersective.RetainedWalk

/-! # The limit at every translate

Averaging P_d(θ+α) against the walks keeps the frequencies fixed.
The limit as the common Poisson parameter grows gives P_{d+1}(θ).
-/
noncomputable section
open Finset Filter Real Squares.LowerAnalytic
open scoped Topology
namespace Intersective.Retained

def tone (n : ℕ) (x : ℝ) := cos (2 * π * (n:ℝ) * x)

@[simp] theorem tone_zero (n : ℕ) : tone n 0 = 1 := by simp [tone]

theorem expand (S : Finset ℕ) (Q d : ℕ) (a : ℕ → ℝ) (a₀ x : ℝ) :
    retained S Q d a a₀ x = a₀ + ∑ n ∈ support S Q d, a n * tone n x := rfl

theorem start (S : Finset ℕ) (Q : ℕ) (a : ℕ → ℝ) (a₀ x : ℝ) :
    retained S Q 0 a a₀ x = cosineSum S id a a₀ x := by simp [retained]

section Linear
variable (P : Finset ℕ) [∀ i : ↥P, Fact i.val.Prime] (d : ℕ) (s : ℝ)

theorem average_const (c : ℝ) : average P d s (fun _ => c) = c := by
  rw [average,← sum_mul,mass_one,one_mul]

theorem average_add (f g : ℝ → ℝ) :
    average P d s (fun x => f x + g x) = average P d s f + average P d s g := by
  simp only [average,mul_add,sum_add_distrib]

theorem average_mul (c : ℝ) (f : ℝ → ℝ) :
    average P d s (fun x => c * f x) = c * average P d s f := by
  simp only [average,mul_left_comm _ c,mul_sum]

theorem average_sum (S : Finset ℕ) (f : ℕ → ℝ → ℝ) :
    average P d s (fun x => ∑ n ∈ S, f n x) = ∑ n ∈ S, average P d s (f n) := by
  simp only [average,mul_sum]
  exact sum_comm

end Linear

section Translating
variable {P : Finset ℕ} [∀ i : ↥P, Fact i.val.Prime] {Q : ℕ}
    (hQ : Q = ∏ p ∈ P, p) {d n : ℕ}

include hQ in
theorem average_translate (hd : Q^d ∣ n) (s θ : ℝ) :
    average P d s (fun x => tone n (θ+x)) = tone n θ * exp (-M P d n * s) := by
  have hw (x : ℝ) : wave n (θ + x) = wave n θ * wave n x := by
    rw [wave,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
    rfl
  have ht := congrArg Complex.re (congrArg (wave n θ * ·) (transform P hQ hd s))
  simp only [mul_sum,mul_left_comm (wave n θ) ((mass P s _ : ℝ) : ℂ),← hw,Complex.re_sum,
    Complex.re_ofReal_mul,Complex.re_mul_ofReal,wave_re] at ht
  exact ht

include hQ in
theorem average_tone (hd : Q^d ∣ n) (s : ℝ) :
    average P d s (tone n) = exp (-M P d n * s) := by
  simpa only [zero_add,tone_zero,one_mul] using average_translate hQ hd s 0

include hQ in
theorem average_retained (S : Finset ℕ) (d : ℕ) (a : ℕ → ℝ) (a₀ s θ : ℝ) :
    average P d s (fun x => retained S Q d a a₀ (θ+x)) =
      a₀ + ∑ n ∈ support S Q d, a n * (tone n θ * exp (-M P d n * s)) := by
  simp only [expand]
  rw [average_add,average_const,average_sum]
  refine congrArg (a₀ + ·) (sum_congr rfl fun n hn => ?_)
  rw [average_mul,average_translate hQ (mem_support.mp hn).2]

include hQ in
theorem F_real (S : Finset ℕ) (d : ℕ) (a : ℕ → ℝ) (a₀ s : ℝ) :
    average P d s (retained S Q d a a₀) =
      (exponentialPolynomial (support S Q d) a (M P d) a₀ s).re := by
  rw [exponentialPolynomial_real,Squares.LowerBound.average]
  simpa only [zero_add,tone_zero,one_mul] using average_retained hQ S d a a₀ s 0

include hQ in
/-- Limit of the translated averages. -/
theorem limit_translate (S : Finset ℕ) (d : ℕ) (a : ℕ → ℝ) (a₀ θ : ℝ) :
    Tendsto (fun s : ℝ => average P d s (fun x => retained S Q d a a₀ (θ+x)))
      atTop (𝓝 (retained S Q (d+1) a a₀ θ)) := by
  have hp (p : ℕ) (hm : p ∈ P) : p.Prime := (Fact.out : (⟨p,hm⟩ : ↥P).val.Prime)
  have he : support S Q (d+1) = (support S Q d).filter (fun n => Q^(d+1) ∣ n) := by
    ext n
    simp only [mem_support,mem_filter]
    exact ⟨fun ⟨h,g⟩ => ⟨⟨h,(pow_dvd_pow Q (Nat.le_succ _)).trans g⟩,g⟩,
      fun ⟨⟨h,_⟩,g⟩ => ⟨h,g⟩⟩
  simp only [average_retained hQ]
  rw [expand,he,sum_filter]
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun n hn => ?_)
  have ht := ((decay_limit hp hQ (mem_support.mp hn).2).const_mul (tone n θ)).const_mul (a n)
  simpa only [mul_ite,mul_one,mul_zero] using ht

include hQ in
theorem nonnegative {S : Finset ℕ} {a : ℕ → ℝ} {a₀ : ℝ}
    (hw : ∀ x, 0 ≤ cosineSum S id a a₀ x) (d : ℕ) (θ : ℝ) : 0 ≤ retained S Q d a a₀ θ := by
  induction d generalizing θ with
  | zero => rw [start]; exact hw _
  | succ d ih =>
    apply ge_of_tendsto (limit_translate hQ S d a a₀ θ)
    filter_upwards [eventually_ge_atTop 0] with s hs
    exact average_nonneg P d hs (fun x => ih _)

end Translating
end Intersective.Retained
