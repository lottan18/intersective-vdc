import Intersective.PrimeExplicitIndex
import Intersective.PrimeExplicitSpecs
import PaperLib.NumberTheory.LFunctions.DirichletExplicitFull
import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH

/-! # Primitive nonprincipal characters under GRH

Use the all-heights explicit formula at T = N. Each absolute-height
band is covered by two ordinary unit bands. GRH puts every zero of
the resulting finite multiset on the critical line. The multiplicity
indexing retains the very same sum at every x.
-/
noncomputable section
open Finset DirichletCharacter
open scoped Classical
namespace Intersective.Shifted

private theorem absolute_band {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) {B : ℝ}
    (hcount : ∀ t : ℝ, (dirichletZeroCount χ (t-1) (t+1):ℝ) ≤
      B * Real.log ((q:ℝ) * (|t|+4))) (N j : ℕ) :
    (∑ z ∈ dirichletZeroFinset χ (-(N:ℝ)) N with ⌊|z.im|⌋₊ = j,
      (dirichletZeroOrder χ z:ℝ)) ≤ 2*B * Real.log ((q:ℝ) * (j+4)) := by
  let Z (t : ℝ) := dirichletZeroFinset χ (t-1) (t+1)
  let S := (dirichletZeroFinset χ (-(N:ℝ)) N).filter (fun z => ⌊|z.im|⌋₊ = j)
  have hsub : S ⊆ Z j ∪ Z (-(j:ℝ)) := by
    intro z hz
    obtain ⟨hz,hj⟩ := mem_filter.mp hz
    obtain ⟨hL,h0,h1,_⟩ := (mem_dirichletZeroFinset hne).mp hz
    have hlo : (j:ℝ) ≤ |z.im| := hj ▸ Nat.floor_le (abs_nonneg z.im)
    have hhi : |z.im| < (j:ℝ)+1 := hj ▸ Nat.lt_floor_add_one |z.im|
    rcases le_total 0 z.im with hpos | hneg
    · rw [abs_of_nonneg hpos] at hlo hhi
      exact mem_union_left _ ((mem_dirichletZeroFinset hne).mpr
        ⟨hL,h0,h1,by linarith,hhi.le⟩)
    · rw [abs_of_nonpos hneg] at hlo hhi
      exact mem_union_right _ ((mem_dirichletZeroFinset hne).mpr
        ⟨hL,h0,h1,by linarith,by linarith⟩)
  have hcard : ∑ z ∈ S, dirichletZeroOrder χ z ≤
      dirichletZeroCount χ ((j:ℝ)-1) (j+1) +
        dirichletZeroCount χ (-(j:ℝ)-1) (-(j:ℝ)+1) := by
    refine (sum_le_sum_of_subset hsub).trans ?_
    exact le_of_le_of_eq (Nat.le_add_right _ _) (sum_union_inter
      (s₁ := Z j) (s₂ := Z (-(j:ℝ))) (f := dirichletZeroOrder χ))
  have hp := hcount (j:ℝ)
  have hm := hcount (-(j:ℝ))
  rw [abs_neg] at hm
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at hp hm
  rw [← Nat.cast_sum]
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add hp hm).trans_eq (by ring)

theorem dirichlet_of_grh (h : TauCeti.GRH) : DirichletExplicitInput := by
  obtain ⟨A,hA,hformula⟩ := exists_psiZero_explicit_formula_all_T
  obtain ⟨B,hB,hcount⟩ := exists_dirichletZeroCount_unit_band_le
  refine ⟨A + 2*B,by positivity,?_⟩
  intro q _ χ hprim hne N hN
  have hN' : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.pos q)
  let Z := dirichletZeroFinset χ (-(N:ℝ)) N
  have hz (z : ℂ) (hmem : z ∈ Z) : z.re = 1/2 ∧ |z.im| ≤ (N:ℝ) := by
    obtain ⟨hL,h0,_,hl,hu⟩ := (mem_dirichletZeroFinset hne).mp hmem
    exact ⟨(h.dirichletGRH χ).re_eq h0 (Or.inl hne) hL,abs_le.mpr ⟨hl,hu⟩⟩
  have hb (j : ℕ) : (∑ z ∈ Z with ⌊|z.im|⌋₊ = j, (dirichletZeroOrder χ z:ℝ)) ≤
      (A + 2*B) * Real.log ((q:ℝ) * (j+4)) := by
    refine (absolute_band χ hne (hcount χ hprim hne) N j).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le)
      (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith [Nat.cast_nonneg (α := ℝ) j])))
  obtain ⟨k,ρ,hρ,hS⟩ := index_zeros Z (dirichletZeroOrder χ) (q := q) hz hb
  refine ⟨k,ρ,dirichletExplicitConst χ,hρ,?_⟩
  intro x hx _
  rw [hS (fun z => (x:ℂ)^z / z)]
  refine (hformula χ hprim hne x N hx hN').trans ?_
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hx0 : 0 ≤ x := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_right hl (min_le_left _ _)) le_rfl) hA.le)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

end Intersective.Shifted
