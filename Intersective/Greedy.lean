import Intersective.Witness

/-! Greedy lower bound in Theorem 1(ii). Select the least remaining
integer and discard it and the larger integers that would conflict. -/
open Finset
namespace Intersective

theorem greedy {F : Set ℤ} (hF : 0 ∉ F) {N : ℕ} (B : Finset ℕ) (hB : B ⊆ Icc 1 N) :
    ∃ A ⊆ B, Avoids F A ∧ B.card ≤ A.card * ((freqs F N).card + 1) := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : B.Nonempty
    · let x := B.min' h
      let C := insert x ((freqs F N).image (fun m => x + m))
      have hx : x ∈ B := min'_mem B h
      have hC : x ∈ C := mem_insert_self _ _
      have hss : B \ C ⊂ B :=
        ⟨sdiff_subset, fun sub => (mem_sdiff.mp (sub hx)).2 hC⟩
      obtain ⟨A,ha,hfree,hcard⟩ := ih (B \ C) hss (Subset.trans sdiff_subset hB)
      have hn : x ∉ A := fun hx' => (mem_sdiff.mp (ha hx')).2 hC
      have hxA (y : ℕ) (hy : y ∈ A) : (y : ℤ) - x ∉ F ∧ (x : ℤ) - y ∉ F := by
        obtain ⟨hyB,hyC⟩ := mem_sdiff.mp (ha hy)
        have hxy : x < y := lt_of_le_of_ne (min'_le B y hyB) (by rintro rfl; contradiction)
        have hyN := (mem_Icc.mp (hB hyB)).2
        have hr : y - x ∉ freqs F N := fun hm =>
          hyC (mem_insert_of_mem (mem_image.mpr ⟨y-x,hm, by omega⟩))
        rw [mem_freqs, show (↑(y-x : ℕ) : ℤ) = (y : ℤ) - x by omega,
          show -((y : ℤ) - x) = x - (y : ℤ) by omega] at hr
        exact not_or.mp (fun hbad => hr ⟨⟨by omega, by omega⟩, hbad⟩)
      refine ⟨insert x A, insert_subset hx (Subset.trans ha sdiff_subset), ?_, ?_⟩
      · intro u hu v hv
        rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
        · simpa using hF
        · exact (hxA _ hv).2
        · exact (hxA _ hu).1
        · exact hfree _ hu _ hv
      · have hc : C.card ≤ (freqs F N).card + 1 := (card_insert_le _ _).trans
          (Nat.add_le_add_right card_image_le 1)
        have hbc := card_le_card (show B ⊆ (B \ C) ∪ C by
          intro b hb
          by_cases hbC : b ∈ C
          · exact mem_union_right _ hbC
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,hbC⟩))
        rw [card_insert_of_notMem hn, add_mul, one_mul]
        exact hbc.trans ((card_union_le _ _).trans (Nat.add_le_add hcard hc))
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅, Subset.rfl, by simp [Avoids], by simp⟩

theorem greedy_delta {F : Set ℤ} (hF : 0 ∉ F) (N : ℕ) (hN : 0 < N) :
    1 / (2 * ((freqs F N).card + 1 : ℝ)) ≤ delta F N := by
  obtain ⟨A, hsub, hfree, hsize⟩ := greedy hF (Icc 1 N) Subset.rfl
  have hA : A.card ≤ D F N := le_sup (f := card) (mem_candidates.mpr ⟨hsub,hfree⟩)
  have hA' : (A.card : ℝ) ≤ 2 * N * delta F N :=
    le_trans (by exact_mod_cast hA) (vdc_bound F N hN)
  have hs : (N : ℝ) ≤ (A.card : ℝ) * ((freqs F N).card + 1 : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hsize
    exact_mod_cast hsize
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N : ℝ))
  rw [mul_one]
  refine hs.trans ((mul_le_mul_of_nonneg_right hA' (by positivity : 0 ≤ ((freqs F N).card + 1 : ℝ))).trans ?_)
  exact le_of_eq (by ring)

end Intersective
