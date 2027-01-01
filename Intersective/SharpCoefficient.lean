import Intersective.PairedLocalDual

/-! # Fourier coefficients of a signed cosine witness

The calculation in DirectSquareHaar works for any set of positive
frequencies. We also need the zero coefficients off the frequency set.
-/
noncomputable section
open Finset MeasureTheory AddCircle
open Intersective.SquareDual
namespace Intersective
namespace WitnessFourier
set_option maxHeartbeats 900000

private theorem haar_fourier (n : ℤ) :
    (∫ x : UnitAddCircle, AddCircle.fourier n x ∂haarAddCircle) =
      if n = 0 then (1:ℂ) else 0 := by
  have h := congrFun (AddCircle.fourierCoeff_const (T := 1) (1:ℂ)) (-n)
  simpa only [AddCircle.fourierCoeff,neg_neg,smul_eq_mul,mul_one,Pi.single_apply,neg_eq_zero] using h

private theorem haar_product (m n : ℤ) :
    (∫ x : UnitAddCircle, AddCircle.fourier m x * AddCircle.fourier (-n) x ∂haarAddCircle) =
      if n = m then (1:ℂ) else 0 := by
  have h := congrFun (AddCircle.fourierCoeff_fourier (T := 1) m) n
  simpa only [AddCircle.fourierCoeff,smul_eq_mul,mul_comm,Pi.single_apply] using h

private theorem integrable_cont {f : UnitAddCircle → ℂ} (hf : Continuous f) :
    Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem haar_term {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∫ x : UnitAddCircle, ((AddCircle.fourier (m:ℤ) x).re:ℂ) * AddCircle.fourier (-(n:ℤ)) x ∂haarAddCircle)
      = if n = m then (1:ℂ)/2 else 0 := by
  have hpos : (n:ℤ) ≠ -(m:ℤ) := by omega
  have he (x : UnitAddCircle) :
      ((AddCircle.fourier (m:ℤ) x).re:ℂ) * AddCircle.fourier (-(n:ℤ)) x =
      (AddCircle.fourier (m:ℤ) x * AddCircle.fourier (-(n:ℤ)) x +
       AddCircle.fourier (-(m:ℤ)) x * AddCircle.fourier (-(n:ℤ)) x) / 2 := by
    rw [← add_mul,AddCircle.fourier_neg (n := (m:ℤ)),Complex.add_conj]
    push_cast
    ring
  simp_rw [he]
  rw [integral_div,integral_add,haar_product,haar_product,ite_eq_right hpos,add_zero]
  · simp only [Int.ofNat_inj]
    split <;> simp
  all_goals apply integrable_cont; fun_prop

variable {F : Set ℤ} {N : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}

def P (F : Set ℤ) (N : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) := poly (freqs F N) id a a₀

theorem continuous_P (F : Set ℤ) (N : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) :
    Continuous (P F N a₀ a) := by
  unfold P poly
  fun_prop

theorem P_nonneg (hw : Witness F N a₀ a) (x : UnitAddCircle) : 0 ≤ P F N a₀ a x := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact (hw.1 t).trans_eq (poly_coe _ _ _ _ _).symm

theorem integral_P (F : Set ℤ) (N : ℕ) (a₀ : ℝ) (a : ℕ → ℝ) :
    (∫ x, P F N a₀ a x ∂haarAddCircle) = a₀ := by
  rw [P,integral_poly]
  refine add_eq_left.mpr (sum_eq_zero fun m hm => ?_)
  have hm0 : 0 < m := (mem_freqs.mp hm).1.1
  rw [coeff,id_eq,haar_fourier,ite_eq_right (by positivity)]
  simp

theorem frequency (F : Set ℤ) (N : ℕ) (a₀ : ℝ) (a : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) :
    (∫ x, (P F N a₀ a x:ℂ) * AddCircle.fourier (-(n:ℤ)) x ∂haarAddCircle) =
      if n ∈ freqs F N then (a n:ℂ)/2 else 0 := by
  let g (m : ℕ) (x : UnitAddCircle) :=
    (a m:ℂ) * (((AddCircle.fourier (m:ℤ) x).re:ℂ) * AddCircle.fourier (-(n:ℤ)) x)
  have hi (m : ℕ) (_ : m ∈ freqs F N) : Integrable (g m) haarAddCircle := by
    apply integrable_cont
    unfold g
    fun_prop
  have he (x : UnitAddCircle) :
      (P F N a₀ a x:ℂ) * AddCircle.fourier (-(n:ℤ)) x =
      (a₀:ℂ) * AddCircle.fourier (-(n:ℤ)) x + ∑ m ∈ freqs F N, g m x := by
    simp only [P,poly,id_eq,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
      add_mul,sum_mul,mul_assoc,g]
  simp_rw [he]
  rw [integral_add (integrable_cont (by fun_prop)) (integrable_finsetSum _ hi),
    integral_const_mul,haar_fourier,ite_eq_right (by simp [hn.ne']),mul_zero,zero_add,
    integral_finsetSum _ hi]
  have term (m : ℕ) (hm : m ∈ freqs F N) :
      (∫ x, g m x ∂haarAddCircle) = if n = m then (a n:ℂ)/2 else 0 := by
    unfold g
    rw [integral_const_mul,haar_term (mem_freqs.mp hm).1.1 hn]
    split
    · subst m; ring
    · simp
  rw [sum_congr rfl term, sum_ite_eq]

end WitnessFourier

open WitnessFourier in
theorem sharp_coefficient {F : Set ℤ} {N : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}
    (hw : Witness F N a₀ a) {n : ℕ} (hn : n ∈ freqs F N) : |a n| ≤ 2 * a₀ := by
  have ht : ‖(a n:ℂ)/2‖ ≤ a₀ := by
    have he := frequency F N a₀ a (mem_freqs.mp hn).1.1
    rw [ite_eq_left hn] at he
    rw [← he]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine Eq.trans ?_ (integral_P F N a₀ a)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ‖(P F N a₀ a x:ℂ) * AddCircle.fourier (-(n:ℤ)) x‖ = _
    rw [norm_mul,AddCircle.fourier_apply,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (P_nonneg hw x)]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat] at ht
  linarith

end Intersective
