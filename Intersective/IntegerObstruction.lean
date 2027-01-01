import Intersective.IntegerValues
import Intersective.CountingDefs

/-! # A missing root modulo q

If F avoids every multiple of q, then averaging any witness over
the q points a/q gives a₀. The point 0 contributes 1. The multiples
of q in [1,N] also give a set with no forbidden difference.
-/
noncomputable section
open Polynomial Finset Filter Real
open scoped Topology
namespace Intersective

def VanDerCorput (F : Set ℤ) : Prop := Tendsto (delta F) atTop (𝓝 0)

def StrongFor (F : Set ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
    delta F N ≤ A * (N:ℝ)^(-c)

theorem StrongFor.vdc {F : Set ℤ} (hs : StrongFor F) : VanDerCorput F := by
  obtain ⟨c,hc,A,_,hA⟩ := hs
  have ht := ((tendsto_rpow_neg_atTop hc).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul A
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => le_delta fun _ _ hw => hw.nonneg) hA

theorem VanDerCorput.mono {F G : Set ℤ} (hF : VanDerCorput F) (h : F ⊆ G) :
    VanDerCorput G :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF
    (fun _ => le_delta fun _ _ hw => hw.nonneg) (delta_mono h)

theorem StrongFor.mono {F G : Set ℤ} (hF : StrongFor F) (h : F ⊆ G) : StrongFor G := by
  obtain ⟨c,hc,A,hA,hb⟩ := hF
  exact ⟨c,hc,A,hA,hb.mono fun N hN => (delta_mono h N).trans hN⟩

section Missing
variable {F : Set ℤ} {q : ℕ} (hq : 0 < q) (hf : ∀ n ∈ F, ¬(q:ℤ) ∣ n)

include hq hf in
theorem grid_obstruction (N : ℕ) : 1 / (q:ℝ) ≤ delta F N := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hd (n : ℕ) (hn : n ∈ freqs F N) : ¬q ∣ n := by
    intro h
    have hi : (q:ℤ) ∣ n := by exact_mod_cast h
    rcases (mem_freqs.mp hn).2 with hpos | hneg
    · exact hf _ hpos hi
    · exact hf _ hneg (dvd_neg.mpr hi)
  have hz (n : ℕ) (hn : n ∈ freqs F N) :
      (∑ b : ZMod q, cos (2 * π * (n:ℝ) * (b.val / (q:ℝ)))) = 0 := by
    simp_rw [← wave_re,← Complex.re_sum,wave_grid,mul_comm (n:ZMod q)]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
    simp [ZMod.natCast_eq_zero_iff,hd n hn]
  apply le_delta
  intro a₀ a hw
  let f (b : ZMod q) := cosineSum (freqs F N) id a a₀ (b.val / q)
  have he : ∑ b : ZMod q, f b = q * a₀ := by
    simp only [f,cosineSum,id_eq,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    rw [sum_comm (s := univ),sum_eq_zero,add_zero]
    intro n hn
    rw [← mul_sum,hz n hn,mul_zero]
  have h0 : f 0 = 1 := by simpa [f] using hw.2
  rw [div_le_iff₀ (by positivity : 0 < (q:ℝ)),mul_comm,← he,← h0]
  exact single_le_sum (f := f) (fun _ _ => hw.1 _) (mem_univ _)

include hq hf in
theorem multiples_avoid (N : ℕ) : N / q ≤ D F N := by
  let A := (Icc 1 (N / q)).image (fun j => q * j)
  have hA : A ∈ candidates F N := by
    apply mem_candidates.mpr
    constructor
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨Nat.mul_pos hq (mem_Icc.mp hj).1,
        (Nat.mul_le_mul_left q (mem_Icc.mp hj).2).trans (Nat.mul_div_le N q)⟩
    · intro x hx y hy hxy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      obtain ⟨k,_,rfl⟩ := mem_image.mp hy
      apply hf _ hxy
      rw [Nat.cast_mul,Nat.cast_mul,← mul_sub]
      exact dvd_mul_right _ _
  have hc : A.card = N / q := by
    unfold A
    rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hq h),Nat.card_Icc,
      Nat.add_sub_cancel]
  exact hc.ge.trans (le_sup (f := card) hA)

end Missing

theorem not_intersective_obstruction {h : ℤ[X]} (hi : ¬Counting.IsIntersective h) :
    ∃ q : ℕ, 0 < q ∧ ∀ N : ℕ,
      1 / (q:ℝ) ≤ delta (allValues h) N ∧ 1 / (q:ℝ) ≤ delta (values h) N ∧
      N / q ≤ D (allValues h) N ∧ N / q ≤ D (values h) N := by
  unfold Counting.IsIntersective at hi
  push Not at hi
  obtain ⟨q,hq,hmiss⟩ := hi
  have hall : ∀ n ∈ allValues h, ¬(q:ℤ) ∣ n := by
    rintro n ⟨_,m,rfl⟩
    exact hmiss m
  have hpos := fun n hn => hall n (values_subset_all _ hn)
  exact ⟨q,hq,fun N => ⟨grid_obstruction hq hall N,grid_obstruction hq hpos N,
    multiples_avoid hq hall N,multiples_avoid hq hpos N⟩⟩

theorem vdc_implies_intersective {h : ℤ[X]} (hv : VanDerCorput (allValues h)) :
    Counting.IsIntersective h := by
  by_contra hn
  obtain ⟨q,hq,h⟩ := not_intersective_obstruction hn
  exact (show 0 < 1 / (q:ℝ) by positivity).not_ge
    (ge_of_tendsto hv (.of_forall fun N => (h N).1))

end Intersective
