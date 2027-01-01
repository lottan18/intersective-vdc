import Intersective.Product

/-! # Positive Fourier multipliers for the simultaneous walk

The frequencies are stored by magnitude. The choice of sign in each mode
is independent of the prime and the depth. We test the jump law on finite
Fourier expansions, so compound Poisson averaging needs only the scalar
exponential series. -/

noncomputable section
open Finset Squares.LowerAnalytic
open scoped Classical
namespace Intersective.Sharp

def phase (F : Set ℤ) (n : ℕ) (x : ℝ) : ℂ :=
  let w := wave n x
  if (n : ℤ) ∈ F then w else starRingEnd ℂ w

variable {F : Set ℤ} {S : Finset ℕ} {u v : ℕ → ℂ}

@[simp] theorem phase_zero (F : Set ℤ) (n : ℕ) : phase F n 0 = 1 := by
  simp [phase, wave]

theorem phase_add (F : Set ℤ) (n : ℕ) (x y : ℝ) :
    phase F n (x+y) = phase F n x * phase F n y := by
  simp only [phase, wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, map_mul]
  split <;> rfl

/-- The symbol of a positive finite measure, tested only on S. -/
def Positive (F : Set ℤ) (S : Finset ℕ) (u : ℕ → ℂ) : Prop :=
  ∀ b : ℕ → ℂ, (∀ x : ℝ, 0 ≤ (∑ n ∈ S, b n * phase F n x).re) →
    0 ≤ (∑ n ∈ S, b n * u n).re

namespace Positive
theorem congr (hu : Positive F S u) (he : ∀ n ∈ S, u n = v n) :
    Positive F S v := by
  intro b hb
  rw [sum_congr rfl (fun n hn => congrArg (b n * ·) (he n hn).symm)]
  exact hu b hb

theorem one : Positive F S (fun _ => 1) := by
  intro b hb
  simpa only [phase_zero] using hb 0

theorem mul (hu : Positive F S u) (hv : Positive F S v) :
    Positive F S (fun n => u n * v n) := by
  intro b hb
  simp only [← mul_assoc]
  apply hv (fun n => b n * u n)
  intro x
  have h := hu (fun n => b n * phase F n x) (fun y => by
    simpa only [phase_add, mul_assoc] using hb (x+y))
  simpa only [mul_right_comm (b _) (phase F _ x)] using h

theorem pow (hu : Positive F S u) (r : ℕ) : Positive F S (fun n => u n ^ r) := by
  induction r with
  | zero => simpa using (one : Positive F S (fun _ => 1))
  | succ r ih => simpa only [pow_succ] using ih.mul hu

theorem add (hu : Positive F S u) (hv : Positive F S v) :
    Positive F S (fun n => u n + v n) := by
  intro b hb
  simp only [mul_add, sum_add_distrib, Complex.add_re]
  exact add_nonneg (hu b hb) (hv b hb)

theorem scale (hu : Positive F S u) {c : ℝ} (hc : 0 ≤ c) :
    Positive F S (fun n => (c:ℂ) * u n) := by
  intro b hb
  simp only [mul_left_comm (b _) (c:ℂ), ← mul_sum, Complex.re_ofReal_mul]
  exact mul_nonneg hc (hu b hb)

theorem sum {ι : Type*} (P : Finset ι) (g : ι → ℕ → ℂ)
    (hg : ∀ i ∈ P, Positive F S (g i)) :
    Positive F S (fun n => ∑ i ∈ P, g i n) := by
  intro b hb
  simp only [mul_sum]
  rw [sum_comm, Complex.re_sum]
  exact sum_nonneg fun i hi => hg i hi b hb

theorem average {ι : Type} [Fintype ι] (x : ι → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    Positive F S (fun n => ∑ i, (w i : ℂ) * phase F n (x i)) :=
  sum univ _ fun i _ => scale (u := fun n => phase F n (x i))
    (fun _ hb => hb (x i)) (hw i)

/-- The zero-step term of the Poisson expansion alone already contributes
the value of the original polynomial at zero. -/
theorem poisson (hu : Positive F S u) (b : ℕ → ℂ)
    (hb : ∀ x : ℝ, 0 ≤ (∑ n ∈ S, b n * phase F n x).re) :
    (∑ n ∈ S, b n).re ≤ (∑ n ∈ S, b n * Complex.exp (u n)).re := by
  have H := hasSum_sum (s := S) fun n _ =>
    (NormedSpace.expSeries_div_hasSum_exp (u n)).mul_left (b n)
  simp only [← Complex.exp_eq_exp_ℂ, ← mul_div_assoc, ← Finset.sum_div] at H
  refine hasSum_le ?_ (hasSum_ite_eq (0:ℕ) (∑ n ∈ S, b n).re) (Complex.hasSum_re H)
  intro r
  by_cases hr : r = 0
  · simp [hr]
  · rw [ite_eq_right hr, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
    exact div_nonneg (hu.pow r b hb) (by positivity)

theorem grid (q : ℕ) [NeZero q] :
    Positive F S (fun n => if q ∣ n then 1 else 0) := by
  refine (average (F := F) (S := S) (fun a : ZMod q => (a.val:ℝ) / q)
    (fun _ => 1 / (q:ℝ)) (fun _ => by positivity)).congr ?_
  intro n _
  have hg : ∑ a : ZMod q, wave n (a.val / (q:ℝ)) =
      if q ∣ n then (q:ℂ) else 0 := by
    simp_rw [wave_grid, mul_comm (n : ZMod q)]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
    simp [ZMod.natCast_eq_zero_iff, Nat.cast_ite]
  have h : ∑ a : ZMod q, phase F n (a.val / (q:ℝ)) =
      if q ∣ n then (q:ℂ) else 0 := by
    by_cases hn : (n:ℤ) ∈ F
    · simpa [phase,hn] using hg
    · simpa [phase,hn,map_sum,apply_ite (starRingEnd ℂ)] using
        congrArg (starRingEnd ℂ) hg
  rw [← mul_sum,h]
  have hq : (q:ℂ) ≠ 0 := NeZero.ne _
  split <;> push_cast <;> simp [hq]

end Positive

theorem phase_re (F : Set ℤ) (n : ℕ) (x : ℝ) :
    (phase F n x).re = Real.cos (2 * Real.pi * (n : ℝ) * x) := by
  unfold phase
  split <;> simp

/-- The compound Poisson law with total intensity s. The zero-step term
gives strict positivity whenever the input at zero is positive. -/
theorem atom {a M : ℕ → ℝ} {a₀ s : ℝ} {z : ℂ}
    (hS : 0 ∉ S) (hM : M 0 = 0)
    (hu : Positive F (insert 0 S) (fun n => (s:ℂ) - (M n:ℂ) * z))
    (hp : ∀ x, 0 ≤ cosineSum S id a a₀ x) :
    Real.exp (-s) * cosineSum S id a a₀ 0 ≤ (exponentialPolynomial S a M a₀ z).re := by
  let b (n : ℕ) : ℂ := if n = 0 then a₀ else a n
  have hb (n : ℕ) (hn : n ∈ S) : b n = (a n:ℂ) :=
    ite_eq_right (show n ≠ 0 from fun e => hS (e ▸ hn))
  have expand (x : ℝ) : (∑ n ∈ insert 0 S, b n * phase F n x).re =
      cosineSum S id a a₀ x := by
    rw [sum_insert hS, Complex.add_re, Complex.re_sum]
    have hb₀ : b 0 = (a₀:ℂ) := by simp [b]
    rw [hb₀,Complex.re_ofReal_mul,phase_re]
    simp only [Nat.cast_zero,mul_zero,zero_mul,Real.cos_zero,mul_one]
    refine congrArg (a₀ + ·) (sum_congr rfl fun n hn => ?_)
    rw [hb n hn, Complex.re_ofReal_mul, phase_re]
    rfl
  have he := hu.poisson b (fun x => (expand x).symm ▸ hp x)
  have h0 := expand 0
  simp only [phase_zero, mul_one] at h0
  rw [h0] at he
  have hid : (∑ n ∈ insert 0 S, b n * Complex.exp ((s:ℂ) - (M n:ℂ) * z)) =
      (Real.exp s : ℂ) * exponentialPolynomial S a M a₀ z := by
    rw [sum_insert hS,hM,Complex.ofReal_zero,zero_mul,sub_zero,Complex.ofReal_exp,
      exponentialPolynomial,mul_add,mul_sum]
    congr 1
    · simp [b, mul_comm]
    · refine sum_congr rfl fun n hn => ?_
      rw [hb n hn,sub_eq_add_neg,Complex.exp_add,neg_mul,mul_left_comm]
  rw [hid,Complex.re_ofReal_mul] at he
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact he

end Intersective.Sharp
