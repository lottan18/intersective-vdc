import Intersective.PairedLocalChoice
import Intersective.GoodReduction

/-!
# Section 7.1. The local families at all prime powers

A single family works for every reduced fraction. A finite maximum
absorbs the losses at small primes. The first column has the stronger
bound of Appendix F for all sufficiently large primes.
-/

noncomputable section
open Polynomial Finset Filter
namespace Intersective.Paired

variable {h : ℤ[X]} {B : Finset ℕ} {A : ℝ}

theorem family_of_choices {X₀ : ℕ}
    (hc : ∀ p : ℕ, ∃ (C : ℕ → Column) (M : ℕ), ∀ [Fact p.Prime], Choice h B A X₀ p C M) :
    ∃ F : Family, Growth h.natDegree F ∧ LocalEstimates h F B A := by
  choose C M hC using hc
  let F : Family := fun p => columns (C p)
  refine ⟨F,⟨fun _ _ _ => ⟨rfl,rfl⟩,?_,X₀,(range (X₀+1)).sup M,?_⟩,
    ⟨?_,?_,X₀,?_⟩⟩
  · intro p hp j i
    let : Fact p.Prime := ⟨hp⟩
    cases j with
    | zero => exact Nat.zero_le _
    | succ j => exact (hC p).lower j i
  · intro p hp j i
    let : Fact p.Prime := ⟨hp⟩
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      refine ((hC p).upper j i).trans (Nat.add_le_add_left ?_ _)
      split
      next hle => exact le_sup (f := M) (mem_range.mpr (by omega : p < X₀+1))
      next hgt => exact ((hC p).no_loss (lt_of_not_ge hgt)).le
  · intro p hp a m hm ha hb
    exact (hC p).bad a m hm ha hb
  · intro p hp a m hm ha hb
    exact (hC p).good a m hm ha hb
  · intro p hp a m hm ha hlarge
    exact (hC p).first a m hm ha hlarge

/-- Cases 1–4 with the conclusion of Appendices E and F as the only
finite-field input apart from Chen–Nechaev. -/
theorem local_family (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h)
    (hgood : ∀ (p : ℕ) [Fact p.Prime], p ∉ B → SymmetricAt h p)
    (hA : 0 ≤ A) (hCN : ChenNechaev h.natDegree A)
    (hpair : ∃ X₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      X₀ < p → SymmetricAt h p → GoodReduction h p →
      let H := h.map (algebraMap ℤ (ZMod p))
      (pairSet H).Nonempty ∧ ∀ a : ZMod p, a ≠ 0 →
        ‖pairAverage H a‖ ≤ 12 * (h.natDegree : ℝ)^2 / Real.sqrt p) :
    ∃ F : Family, Growth h.natDegree F ∧ LocalEstimates h F B A := by
  have hn : h ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨N,hN⟩ := hpair
  obtain ⟨R,hR⟩ := eventually_atTop.1 (good_reduction hn)
  let X₀ := max (max N R) (max (B.sup id) (2^(4*h.natDegree+12)))
  apply family_of_choices (X₀ := X₀)
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    by_cases hb : p ∈ B
    · have hsmall : p ≤ X₀ :=
        (le_sup (f := id) hb).trans ((le_max_left _ _).trans (le_max_right _ _))
      exact ⟨fun n => atRoot (quasiRoot h hi p) (n+1),0, fun [_] => choice_bad hk hi hA hCN hb hsmall⟩
    have hs := hgood p hb
    rcases le_or_gt p X₀ with hsmall|hlarge
    · obtain ⟨D,he⟩ := Perturbation.small hs
      exact ⟨D.column,D.loss,fun [_] => choice_small hb hsmall D he⟩
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hlarge
    obtain ⟨hNp,hRp⟩ := max_lt_iff.mp h₁
    have hlt := (max_lt_iff.mp h₂).2
    have hk' : h.natDegree < p :=
      (show h.natDegree ≤ 4*h.natDegree+12 by omega).trans_lt (Nat.lt_two_pow_self.trans hlt)
    have hg : GoodReduction h p := hR p hRp.le
    obtain ⟨D,hu⟩ := Perturbation.large hs hg hk'
    obtain ⟨hne,hbound⟩ := hN p hNp hs hg
    exact ⟨largeColumns D hne,D.loss,fun [_] => choice_large hb hlt D hu hne hbound⟩
  · exact ⟨fun _ => single 0 0,0, by intro h'; exact (hp h'.out).elim⟩

end Intersective.Paired
