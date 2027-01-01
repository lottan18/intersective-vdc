import Intersective.PairDefs

/-! # Appendix E. Removing the critical coordinates -/

open Finset Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Intersective

variable {p : ℕ} [Fact p.Prime] {h : (ZMod p)[X]}

theorem pairSet_subset (h : (ZMod p)[X]) : pairSet h ⊆ allPairs h :=
  filter_subset _ _

theorem swap_mem_pairSet {z : ZMod p × ZMod p} (hz : z ∈ pairSet h) :
    z.swap ∈ pairSet h := by
  obtain ⟨he, hd⟩ := mem_pairSet.mp hz
  exact mem_pairSet.mpr ⟨by rwa [Prod.fst_swap, Prod.snd_swap, add_comm],
    by rwa [Prod.fst_swap, Prod.snd_swap, mul_comm]⟩

theorem pairSet_nonempty_of_simple_root {z : ZMod p}
    (hz : h.eval z = 0) (hd : h.derivative.eval z ≠ 0) :
    1 ≤ (pairSet h).card :=
  card_pos.mpr ⟨(z,z), mem_pairSet.mpr ⟨by simp [hz], mul_ne_zero hd hd⟩⟩

theorem derivative_ne_zero_of_simple {z : ZMod p} (hd : h.derivative.eval z ≠ 0) :
    h.derivative ≠ 0 := fun he => hd (by rw [he, eval_zero])

private def criticalLeft (h : (ZMod p)[X]) :=
  (allPairs h).filter (fun z => h.derivative.eval z.1 = 0)

private lemma roots_card (f : (ZMod p)[X]) : f.roots.toFinset.card ≤ f.natDegree :=
  card_le_degree_of_subset_roots fun _ hx => Multiset.mem_toFinset.mp hx

private theorem criticalLeft_card (hd : h.derivative ≠ 0) :
    (criticalLeft h).card ≤ h.natDegree * (h.natDegree - 1) := by
  have hc : h.derivative.roots.toFinset.card ≤ h.natDegree - 1 :=
    (roots_card _).trans (natDegree_derivative_le h)
  apply le_trans _ (Nat.mul_le_mul_left _ hc)
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) ?_ _ ?_
  · intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hd).mpr (mem_filter.mp hz).2)
  intro x _
  let g := h - C (-h.eval x)
  have hg : g ≠ 0 := by
    intro hz
    have he : h = C (-h.eval x) := sub_eq_zero.mp hz
    exact hd (by conv_lhs => rw [he]; rw [derivative_C])
  have hbound : g.roots.toFinset.card ≤ h.natDegree := by
    simpa only [g, natDegree_sub_C] using roots_card g
  apply le_trans _ hbound
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro z hz
    obtain ⟨hz, hx⟩ := mem_filter.mp hz
    have he := mem_allPairs.mp (mem_filter.mp hz).1
    exact Multiset.mem_toFinset.mpr ((mem_roots hg).mpr (by
      rw [IsRoot.def, show g = _ from rfl, eval_sub, eval_C, sub_neg_eq_add, add_comm, ← hx]
      exact he))
  · intro z hz z' hz' he
    exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm) he

/-- At most 2k(k−1) pairs have a critical coordinate. -/
theorem excluded_pairs_card (hd : h.derivative ≠ 0) :
    (allPairs h \ pairSet h).card ≤ 2 * h.natDegree * (h.natDegree - 1) := by
  have hsub : allPairs h \ pairSet h ⊆ criticalLeft h ∪ (criticalLeft h).image Prod.swap := by
    intro z hz
    obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
    have hzero : h.derivative.eval z.1 * h.derivative.eval z.2 = 0 :=
      by_contra fun h' => hn (mem_filter.mpr ⟨hz,h'⟩)
    rcases mul_eq_zero.mp hzero with hl|hr
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hz,hl⟩))
    · refine mem_union.mpr (.inr (mem_image.mpr ⟨z.swap, mem_filter.mpr ⟨?_,hr⟩,rfl⟩))
      exact mem_allPairs.mpr (by rw [Prod.fst_swap, Prod.snd_swap, add_comm]; exact mem_allPairs.mp hz)
  have hcard := criticalLeft_card hd
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ h.natDegree * (h.natDegree - 1) + h.natDegree * (h.natDegree - 1) :=
      Nat.add_le_add hcard (card_image_le.trans hcard)
    _ = _ := by ring

/-- The involution interchanging the coordinates conjugates every summand. -/
theorem pairAverage_conj (h : (ZMod p)[X]) (a : ZMod p) :
    conj (pairAverage h a) = pairAverage h a := by
  rw [pairAverage, map_div₀, map_natCast, map_sum]
  congr 1
  refine sum_bij' (fun z _ => z.swap) (fun z _ => z.swap)
    (fun _ hz => swap_mem_pairSet hz) (fun _ hz => swap_mem_pairSet hz)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro z hz
  rw [← AddChar.map_neg_eq_conj, ← mul_neg, Prod.fst_swap,
    ← eq_neg_of_add_eq_zero_right (mem_pairSet.mp hz).1]

theorem pairAverage_im (h : (ZMod p)[X]) (a : ZMod p) :
    (pairAverage h a).im = 0 := by
  have he := congrArg Complex.im (pairAverage_conj h a)
  rw [Complex.conj_im] at he
  linarith

theorem pairAverage_cos (h : (ZMod p)[X]) (a : ZMod p) :
    (pairAverage h a).re =
      (∑ z ∈ pairSet h, Real.cos (2 * Real.pi * ((a * h.eval z.1).val : ℝ) / p)) /
        (pairSet h).card := by
  rw [pairAverage, Complex.div_natCast_re, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  let u := a * h.eval z.1
  have he : ZMod.stdAddChar u = Complex.exp
      (↑(2 * Real.pi * (u.val : ℝ) / p) * Complex.I) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    push_cast
    congr 1
    ring
  rw [he, Complex.exp_ofReal_mul_I_re]

end Intersective
