import PaperLib.NumberTheory.ExponentialSum.WeylInequality

/-! # The linear exponential sum bound on the symmetric difference interval -/
noncomputable section
open Finset
namespace Intersective

theorem bourgain_linear {α : ℝ} {p : ℤ} {q M N : ℕ} (hq : 1 ≤ q)
    (hcop : p.natAbs.Coprime q) (hap : |α - (p:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2) :
    (∑ m ∈ Icc (-(M:ℤ)) (M:ℤ), Real.linearExpBound N ((m:ℝ) * α)) ≤
      (N:ℝ) + 2 * (((M:ℝ) / q + 1) * (3 * (N:ℝ) + (q:ℝ)*(1 + Real.log (q:ℝ)))) := by
  let F (m : ℤ) := Real.linearExpBound N ((m:ℝ)*α)
  let G (m : ℕ) := Real.linearExpBound N ((m:ℝ)*α)
  have hpos : ∑ m ∈ Icc (1:ℤ) M, F m = ∑ m ∈ Icc 1 M, G m := by
    symm
    apply sum_bij (fun (m : ℕ) _ => (m:ℤ))
    · intro m hm
      rw [mem_Icc] at *
      omega
    · intro m _ n _ h
      omega
    · intro n hn
      rw [mem_Icc] at hn
      exact ⟨n.toNat,mem_Icc.mpr (by omega),by omega⟩
    · intro m _
      simp [F,G]
  have hneg : ∑ m ∈ Icc (-(M:ℤ)) (-1), F m = ∑ m ∈ Icc (1:ℤ) M, F m := by
    apply sum_bij (fun m _ => -m)
    · intro m hm
      rw [mem_Icc] at *
      omega
    · intro m _ n _ h
      omega
    · intro n hn
      rw [mem_Icc] at hn
      exact ⟨-n,mem_Icc.mpr (by omega),neg_neg _⟩
    · intro m _
      simp only [F,Int.cast_neg,neg_mul,Real.linearExpBound_eq_of_distInt,Real.distInt_neg]
  have hsplit : Icc (-(M:ℤ)) M = insert 0 (Icc (-(M:ℤ)) (-1) ∪ Icc (1:ℤ) M) := by
    ext m
    simp only [mem_Icc, mem_insert, mem_union]
    omega
  have hdis : Disjoint (Icc (-(M:ℤ)) (-1)) (Icc (1:ℤ) M) := by
    rw [disjoint_left]
    intro m hl hr
    rw [mem_Icc] at hl hr
    omega
  change (∑ m ∈ Icc (-(M:ℤ)) M, F m) ≤ _
  rw [hsplit,sum_insert (by simp),sum_union hdis,hneg,hpos,← two_mul,
    show F 0 = N by simp [F]]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (PaperLib.Real.sum_Icc_linearExpBound_le hq hcop hap) (by norm_num))

end Intersective
