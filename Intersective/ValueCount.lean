import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Theorem 1(ii). Counting the nonzero polynomial values in a symmetric interval. -/
open Filter Polynomial
namespace Intersective

def values (h : ℤ[X]) : Set ℤ :=
  {z | z ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ h.eval (n : ℤ) = z}

/-- Polynomial growth gives an eventual bound for the input in terms of the value. -/
private theorem input_growth (h : ℤ[X]) (hk : 2 ≤ h.natDegree) :
    ∃ A : ℝ, 0 < A ∧ ∃ T : ℕ, ∀ n : ℕ, T ≤ n →
      (n : ℝ)^h.natDegree ≤ A * |((h.eval (n : ℤ) : ℤ) : ℝ)| := by
  have hn : h ≠ 0 := by intro he; simp [he] at hk
  have hd : (X ^ h.natDegree : ℝ[X]).degree ≤ (h.map (Int.castRingHom ℝ)).degree := by
    rw [degree_X_pow, degree_map_eq_of_injective (by exact Int.cast_injective),
      degree_eq_natDegree hn]
  have ho := (Polynomial.isBigO_atTop_of_degree_le _ _ hd).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨A,hA,ha⟩ := ho.exists_pos
  obtain ⟨T,ht⟩ := eventually_atTop.1 ha.bound
  refine ⟨A,hA,T,fun n hn => ?_⟩
  have he : (h.map (Int.castRingHom ℝ)).eval (n : ℝ) = ((h.eval (n : ℤ) : ℤ) : ℝ) := by
    simp
  simpa [he, Real.norm_eq_abs] using ht n hn

/-- The number of distinct absolute values in [1,N] is O_h(N^(1/k)).
The statement for arbitrary subsets also handles the case of repeated values. -/
theorem value_count (h : ℤ[X]) (hk : 2 ≤ h.natDegree) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ m ∈ S, m ≤ N ∧ ((m : ℤ) ∈ values h ∨ -(m : ℤ) ∈ values h)) →
      (S.card : ℝ) ≤ C * (N : ℝ) ^ ((1:ℝ)/h.natDegree) := by
  obtain ⟨A,hA,T,ht⟩ := input_growth h hk
  let a := (1 : ℝ) / h.natDegree
  have ha : 0 ≤ a := by unfold a; positivity
  let C := (T : ℝ) + A ^ a
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro S hs
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hsub : S ⊆ (Finset.Icc 1 ⌊C * (N : ℝ)^a⌋₊).image
      (fun n : ℕ => (h.eval (n : ℤ)).natAbs) := by
    intro m hm
    obtain ⟨hmN,hmv⟩ := hs m hm
    obtain ⟨n,hn,he,habs⟩ : ∃ n : ℕ, 0 < n ∧ (h.eval (n : ℤ)).natAbs = m ∧
        |((h.eval (n : ℤ) : ℤ) : ℝ)| = m := by
      rcases hmv with ⟨_,n,hn,he⟩|⟨_,n,hn,he⟩ <;> exact ⟨n,hn,by simp [he],by simp [he]⟩
    refine Finset.mem_image.mpr ⟨n,Finset.mem_Icc.mpr ⟨hn,Nat.le_floor ?_⟩,he⟩
    by_cases hnt : T ≤ n
    · have hpow := ht n hnt
      rw [habs] at hpow
      have hmn : (m : ℝ) ≤ N := by exact_mod_cast hmN
      have hr := Real.rpow_le_rpow (by positivity)
        (hpow.trans (mul_le_mul_of_nonneg_left hmn hA.le)) ha
      rw [Real.mul_rpow hA.le (by positivity),
        show ((n : ℝ)^h.natDegree)^a = n from by
          rw [show a = (h.natDegree : ℝ)⁻¹ by exact one_div _]
          exact Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hr
      exact hr.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ T)) (by positivity))
    · calc
        (n : ℝ) ≤ T := by exact_mod_cast (by omega : n ≤ T)
        _ ≤ C := le_add_of_nonneg_right (by positivity)
        _ ≤ _ := le_mul_of_one_le_right hc.le (Real.one_le_rpow hN' ha)
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))

end Intersective
