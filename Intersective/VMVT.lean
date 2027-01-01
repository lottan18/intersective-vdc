import Intersective.VMVTDefs
import PaperLib.Analysis.NonlinearKineticDecoupling.VinogradovMeanValue

/-! # Critical Vinogradov estimate on a zero-based interval

The nested efficient congruencing proof counts tuples in [1,N]. By
the binomial theorem, translating both tuples by one preserves every
power-sum equation up to the required degree.
-/
noncomputable section
open Finset MeasureTheory
namespace Intersective

private theorem shift_power_sums {s d N : ℕ} {x y : Fin s → Fin N}
    (h : ∀ j : Fin d, (∑ i, ((x i).val : ℤ)^(j.val+1)) =
      ∑ i, ((y i).val : ℤ)^(j.val+1)) (j : Fin d) :
    (∑ i, ((x i).val+1)^(j.val+1)) = ∑ i, ((y i).val+1)^(j.val+1) := by
  have he (r : ℕ) (hr : r ≤ d) :
      (∑ i, (x i).val^r) = ∑ i, (y i).val^r := by
    cases r with
    | zero => simp
    | succ r => exact_mod_cast h ⟨r,hr⟩
  simp_rw [add_pow, one_pow, mul_one]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin s)))]
  refine sum_congr rfl fun r hr => ?_
  rw [← sum_mul, ← sum_mul, he r (by have := mem_range.mp hr; omega)]

/-- The exact critical exponent d(d+1)/2 for every positive degree. -/
theorem critical_vmvt {d : ℕ} (hd : 1 ≤ d) : CriticalVMVT d := by
  intro ε he
  obtain ⟨A,hA,hcount⟩ := bourgainDemeterGuth_vinogradovMeanValue_critical hd he
  refine ⟨A,hA,?_⟩
  intro N hN s
  refine le_trans ?_ (hcount N hN)
  apply Nat.cast_le.mpr
  rw [vinogradovCount]
  apply card_le_card
  intro xy hxy
  exact mem_filter.mpr ⟨mem_univ _,shift_power_sums (mem_filter.mp hxy).2⟩

end Intersective
