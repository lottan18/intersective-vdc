import Intersective.Iteration

/-! # The greedy lower bound on h(ℤ)

The nonpositive inputs are 1−n with n ≥ 1. Counting the values of
h(X) and h(1−X) separately therefore gives the same order of growth.
-/
noncomputable section
open Polynomial Finset Filter Real
namespace Intersective

theorem values_subset_all (h : ℤ[X]) : values h ⊆ allValues h := by
  rintro z ⟨hz,n,_,he⟩
  exact ⟨hz,n,he⟩

theorem allValues_eq_union (h : ℤ[X]) :
    allValues h = values h ∪ values (h.comp (C 1 - X)) := by
  ext z
  constructor
  · rintro ⟨hz,n,he⟩
    by_cases hpos : 0 < n
    · left
      exact ⟨hz,n.toNat,by omega,by rwa [Int.toNat_of_nonneg hpos.le]⟩
    · right
      refine ⟨hz,(1-n).toNat,by omega,?_⟩
      rw [eval_comp,eval_sub,eval_C,eval_X,Int.toNat_of_nonneg (by omega),sub_sub_cancel]
      exact he
  · rintro (hpos | ⟨hz,n,_,he⟩)
    · exact values_subset_all h hpos
    · rw [eval_comp] at he
      exact ⟨hz,_,he⟩

theorem freqs_union (F G : Set ℤ) (N : ℕ) :
    freqs (F ∪ G) N = freqs F N ∪ freqs G N := by
  ext n
  simp only [mem_freqs,Finset.mem_union,Set.mem_union]
  tauto

theorem all_value_count (h : ℤ[X]) (hk : 2 ≤ h.natDegree) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ((freqs (allValues h) N).card:ℝ) ≤ C * (N:ℝ)^((1:ℝ)/h.natDegree) := by
  let g := h.comp (C 1 - X)
  have hd : g.natDegree = h.natDegree := by
    unfold g
    rw [natDegree_comp,← neg_sub X (C 1),natDegree_neg,natDegree_X_sub_C,mul_one]
  obtain ⟨A,hA,ha⟩ := value_count h hk
  obtain ⟨B,hB,hb⟩ := value_count g (by rwa [hd])
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb] with N hh hg
  have hh' := hh (freqs (values h) N) (fun n hn =>
    ⟨(mem_freqs.mp hn).1.2,(mem_freqs.mp hn).2⟩)
  have hg' := hg (freqs (values g) N) (fun n hn =>
    ⟨(mem_freqs.mp hn).1.2,(mem_freqs.mp hn).2⟩)
  rw [hd] at hg'
  rw [allValues_eq_union,freqs_union,add_mul]
  exact (Nat.cast_le.mpr (card_union_le _ _)).trans (by rw [Nat.cast_add]; exact add_le_add hh' hg')

/-- The greedy argument applies to the full integer image. -/
theorem power_lower_all (h : ℤ[X]) (hk : 2 ≤ h.natDegree) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * (N:ℝ)^(-(1:ℝ) / h.natDegree) ≤ delta (allValues h) N := by
  obtain ⟨C,hC,hc⟩ := all_value_count h hk
  refine ⟨1 / (2*(C+1)),by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with N hsize hN
  have h0 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ht := one_le_rpow h0 (by positivity : 0 ≤ (1:ℝ)/h.natDegree)
  refine le_trans ?_ (greedy_delta (F := allValues h) (fun h => h.1 rfl) N hN)
  rw [neg_div,rpow_neg (by positivity),← div_eq_mul_inv,div_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

end Intersective
