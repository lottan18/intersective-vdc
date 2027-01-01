import Squares.Transfer
import Intersective.Sector
import Mathlib.Analysis.Fourier.ZMod
namespace Squares.LowerAnalytic

noncomputable def exponentialPolynomial {ι : Type*} (S : Finset ι)
    (a M : ι → ℝ) (a₀ : ℝ) (w : ℂ) : ℂ :=
  (a₀ : ℂ) + ∑ n ∈ S, (a n : ℂ) * Complex.exp (-(M n : ℂ) * w)

theorem exponentialPolynomial_differentiable {ι : Type*} (S : Finset ι)
    (a M : ι → ℝ) (a₀ : ℝ) : Differentiable ℂ (exponentialPolynomial S a M a₀) := by
  unfold exponentialPolynomial
  fun_prop

theorem exponentialPolynomial_entire {ι : Type*} (S : Finset ι)
    (a M : ι → ℝ) (a₀ : ℝ) (w : ℂ) : AnalyticAt ℂ (exponentialPolynomial S a M a₀) w :=
  (exponentialPolynomial_differentiable S a M a₀).analyticAt w

theorem exponentialPolynomial_real {ι : Type*} (S : Finset ι)
    (a M : ι → ℝ) (a₀ s : ℝ) :
    (exponentialPolynomial S a M a₀ (s : ℂ)).re = LowerBound.average S a M a₀ s := by
  simp [exponentialPolynomial, LowerBound.average, Complex.exp_re]

end Squares.LowerAnalytic

/-! The prime-by-prime expansion in §§9 and 10. Keeping the index type
abstract lets us apply the same calculation to squares and to each P_j. -/
open Finset Squares.LowerAnalytic
noncomputable section
namespace Intersective

def cosineSum {α : Type*} (S : Finset α) (f : α → ℕ) (a : α → ℝ) (a₀ x : ℝ) :=
  a₀ + ∑ n ∈ S, a n * Real.cos (2 * Real.pi * (f n : ℝ) * x)

def wave (m : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * (m : ℝ) * x) * Complex.I)

@[simp] lemma wave_re (m : ℕ) (x : ℝ) :
    (wave m x).re = Real.cos (2 * Real.pi * (m : ℝ) * x) :=
  Complex.exp_ofReal_mul_I_re _

lemma wave_grid {p : ℕ} [NeZero p] (m : ℕ) (x : ZMod p) :
    wave m (x.val / (p : ℝ)) = ZMod.stdAddChar ((m : ZMod p) * x) := by
  have he : (m : ZMod p) * x = ((m * x.val : ℕ) : ZMod p) := by simp
  rw [he, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, wave]
  congr 1
  push_cast
  ring

section Product
variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
  (w b : (i : ι) → κ i → ℝ)

theorem convolution_fourier (m : ℕ) :
    (∏ i, ∑ x, (w i x : ℂ) * wave m (b i x)) =
    ∑ x : ∀ i, κ i, ((∏ i, w i (x i) : ℝ) : ℂ) * wave m (∑ i, b i (x i)) := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib, Complex.ofReal_prod]
  congr 1
  simp only [wave, ← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, ← mul_sum]

theorem product_average_re {α : Type} (S : Finset α) (f : α → ℕ) (a M : α → ℝ) (a₀ : ℝ)
    (z : ℂ) (hw : ∀ i, ∑ x, w i x = 1)
    (hF : ∀ n ∈ S, (Complex.exp (-(M n : ℂ) * z)).re =
      (∏ i, ∑ x, (w i x : ℂ) * wave (f n) (b i x)).re) :
    (exponentialPolynomial S a M a₀ z).re =
      ∑ x : ∀ i, κ i, (∏ i, w i (x i)) * cosineSum S f a a₀ (∑ i, b i (x i)) := by
  have hmass : (∑ x : ∀ i, κ i, ∏ i, w i (x i)) = 1 := by
    rw [← Fintype.prod_sum w]; simp [hw]
  unfold exponentialPolynomial cosineSum
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul,
    mul_add, sum_add_distrib]
  rw [← sum_mul, hmass, one_mul]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun n hn => ?_
  rw [hF n hn, convolution_fourier, Complex.re_sum, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Complex.re_ofReal_mul, wave_re]
  simp only [← mul_sum]
  ring

theorem product_average_atom_re {α : Type} (S : Finset α) (f : α → ℕ) (a M : α → ℝ)
    (a₀ : ℝ) (z : ℂ) (hw : ∀ i, ∑ x, w i x = 1)
    (hF : ∀ n ∈ S, (Complex.exp (-(M n : ℂ) * z)).re =
      (∏ i, ∑ x, (w i x : ℂ) * wave (f n) (b i x)).re)
    (hw0 : ∀ i x, 0 ≤ w i x) (hP : ∀ x, 0 ≤ cosineSum S f a a₀ x)
    (o : ∀ i, κ i) (ho : ∀ i, b i (o i) = 0) :
    (∏ i, w i (o i)) * cosineSum S f a a₀ 0 ≤ (exponentialPolynomial S a M a₀ z).re := by
  rw [product_average_re w b S f a M a₀ z hw hF]
  have h := single_le_sum (f := fun x : ∀ i, κ i =>
    (∏ i, w i (x i)) * cosineSum S f a a₀ (∑ i, b i (x i)))
    (fun x _ => mul_nonneg (prod_nonneg fun i _ => hw0 i _) (hP _)) (mem_univ o)
  simpa only [ho, sum_const_zero] using h

theorem product_average_atom {α : Type} (S : Finset α) (f : α → ℕ) (a M : α → ℝ)
    (a₀ : ℝ) (z : ℂ) (hw : ∀ i, ∑ x, w i x = 1)
    (hF : ∀ n ∈ S, Complex.exp (-(M n : ℂ) * z) =
      ∏ i, ∑ x, (w i x : ℂ) * wave (f n) (b i x))
    (hw0 : ∀ i x, 0 ≤ w i x) (hP : ∀ x, 0 ≤ cosineSum S f a a₀ x)
    (o : ∀ i, κ i) (ho : ∀ i, b i (o i) = 0) :
    (∏ i, w i (o i)) * cosineSum S f a a₀ 0 ≤ (exponentialPolynomial S a M a₀ z).re :=
  product_average_atom_re w b S f a M a₀ z hw
    (fun n hn => congrArg Complex.re (hF n hn)) hw0 hP o ho

end Product

theorem exponentialPolynomial_ofReal {α : Type*} (S : Finset α)
    (a M : α → ℝ) (a₀ r : ℝ) :
    exponentialPolynomial S a M a₀ r = ((exponentialPolynomial S a M a₀ r).re : ℂ) := by
  rw [exponentialPolynomial_real]
  simp [exponentialPolynomial, Squares.LowerBound.average, Complex.ofReal_exp]

end Intersective
