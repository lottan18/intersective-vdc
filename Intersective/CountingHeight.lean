import Intersective.CountingDefs

/-!
## Theorem 3, the height estimate used in §9

The coefficient bound invoked as Gel'fond's lemma is derived from
the multiplicativity of Mahler measure and Mathlib's two coefficient inequalities.
The precise constant is irrelevant to the count.
-/
noncomputable section
open Polynomial Finset
namespace Intersective.Counting

def height (f : ℤ[X]) : ℕ := f.support.sup fun i => (f.coeff i).natAbs

lemma heightLE_iff {f : ℤ[X]} {H : ℕ} : HeightLE f H ↔ height f ≤ H := by
  unfold height
  rw [Finset.sup_le_iff]
  constructor
  · exact fun h i _ => h i
  · intro h i
    by_cases hi : i ∈ f.support
    · exact h i hi
    · simp [notMem_support_iff.mp hi]

lemma height_pos {f : ℤ[X]} (hf : f ≠ 0) : 0 < height f := by
  by_contra! h
  have hzero := heightLE_iff.mpr h
  apply hf
  ext i
  simpa using hzero i

private lemma mapped_coeff (f : ℤ[X]) (i : ℕ) :
    ‖(f.map (Int.castRingHom ℂ)).coeff i‖ = ((f.coeff i).natAbs : ℝ) := by
  rw [coeff_map]
  simp

theorem norm_eq_height (f : ℤ[X]) :
    (f.map (Int.castRingHom ℂ)).supNorm = (height f : ℝ) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (f.map (Int.castRingHom ℂ)).exists_eq_supNorm
    rw [hi, mapped_coeff]
    exact_mod_cast (heightLE_iff.mpr (le_refl (height f)) i)
  · by_cases hf : f = 0
    · simp [hf, height]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup f.support
      (Polynomial.support_nonempty.mpr hf) (fun i => (f.coeff i).natAbs)
    unfold height
    rw [hi, ← mapped_coeff]
    exact Polynomial.le_supNorm _ _

private def M (f : ℤ[X]) := (f.map (Int.castRingHom ℂ)).mahlerMeasure

private lemma height_le_mahler {f : ℤ[X]} {k : ℕ} (hd : f.natDegree ≤ k) :
    (height f : ℝ) ≤ (2 : ℝ)^k * M f := by
  rw [← norm_eq_height]
  let g := f.map (Int.castRingHom ℂ)
  have hd' : g.natDegree ≤ k := Polynomial.natDegree_map_le.trans hd
  apply g.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure.trans
  apply mul_le_mul_of_nonneg_right _ g.mahlerMeasure_nonneg
  exact_mod_cast (Nat.choose_le_two_pow g.natDegree (g.natDegree / 2)).trans
    (Nat.pow_le_pow_right (by decide) hd')

private lemma mahler_le_height {f : ℤ[X]} {k : ℕ} (hd : f.natDegree ≤ k) :
    M f ≤ (k + 1 : ℝ) * height f := by
  rw [← norm_eq_height]
  let g := f.map (Int.castRingHom ℂ)
  have hd' : g.natDegree ≤ k := Polynomial.natDegree_map_le.trans hd
  apply g.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm.trans
  apply mul_le_mul_of_nonneg_right _ g.supNorm_nonneg
  apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  nlinarith [show (g.natDegree : ℝ) ≤ k by exact_mod_cast hd']

def heightConstant (k : ℕ) := ((2 : ℕ)^k)^2 * (2^k * (k+1))

/-- Gel'fond's bound in the form needed for the factorization h = g²u. -/
theorem gelfond_sq_mul {k H : ℕ} {g u : ℤ[X]} (hg : g ≠ 0) (hu : u ≠ 0)
    (hd : (g^2 * u).natDegree = k) (hh : HeightLE (g^2 * u) H) :
    height g ^ 2 * height u ≤ heightConstant k * H := by
  have hd' := hd
  rw [natDegree_mul (pow_ne_zero 2 hg) hu, natDegree_pow] at hd'
  have h1 := height_le_mahler (k := k) (f := g) (by omega)
  have h2 := height_le_mahler (k := k) (f := u) (by omega)
  have h3 := mahler_le_height hd.le
  have h4 : M (g^2 * u) = M g ^ 2 * M u := by
    simp only [M, pow_two, Polynomial.map_mul, mahlerMeasure_mul]
  have h5 : (height (g^2 * u) : ℝ) ≤ H := by exact_mod_cast (heightLE_iff.mp hh)
  suffices (height g : ℝ)^2 * height u ≤ ((2 : ℝ)^k)^2 * (2^k * (k + 1)) * H by
    unfold heightConstant
    exact_mod_cast this
  calc
    _ ≤ ((2 : ℝ)^k * M g)^2 * ((2 : ℝ)^k * M u) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) h2 (by positivity) (by positivity)
    _ = ((2 : ℝ)^k)^2 * 2^k * M (g^2 * u) := by rw [h4]; ring
    _ ≤ ((2 : ℝ)^k)^2 * 2^k * ((k + 1) * H) := by
      exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h5 (by positivity)))
        (by positivity)
    _ = _ := by ring

end Intersective.Counting
