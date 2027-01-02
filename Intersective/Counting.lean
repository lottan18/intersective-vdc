import Intersective.CountingSum
import Intersective.Factors

/-!
## Theorem 3. Almost every intersective polynomial is squarefree (§9).

For degrees at least three, count the choices in h = g²u by the height of g.
For quadratics count the choices in h = c(X − a)² by the size of the integral root.
-/
noncomputable section
open Polynomial Finset Filter Asymptotics
open scoped Classical
namespace Intersective.Counting

/-- For a nonzero polynomial, simplicity is exactly the absence of
repetitions in its multiset of complex roots. -/
theorem isSimple_iff_nodup {f : ℤ[X]} (hf : f ≠ 0) :
    IsSimple f ↔ (f.map (Int.castRingHom ℂ)).roots.Nodup := by
  have h : f.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (by exact Int.cast_injective)).mpr hf
  exact (nodup_roots_iff_of_splits h (IsAlgClosed.splits _)).symm

/-- Intersective polynomials of degree k and height at most H with no repeated complex root. -/
def simpleFamily (k H : ℕ) : Finset ℤ[X] := (family k H).filter IsSimple

/-- Intersective polynomials in the same box with a repeated complex root. -/
def repeatedFamily (k H : ℕ) : Finset ℤ[X] := (family k H).filter fun f => ¬ IsSimple f

theorem card_partition (k H : ℕ) :
    (simpleFamily k H).card + (repeatedFamily k H).card = (family k H).card :=
  card_filter_add_card_filter_not IsSimple

private lemma height_C (a : ℤ) : height (C a) = a.natAbs := by
  refine le_antisymm (heightLE_iff.mp ?_) ?_
  · intro i
    rw [coeff_C]; split <;> simp
  · simpa using (heightLE_iff.mpr (le_refl (height (C a))) 0)

/-- The two outer coefficients are c and ca², giving |c| max(1,|a|)² ≤ H. -/
lemma quadratic_height {a c : ℤ} {H : ℕ}
    (hh : HeightLE ((X - C a)^2 * C c) H) :
    (max 1 (height (C a)))^2 * height (C c) ≤ H := by
  rw [height_C, height_C]
  rcases le_total 1 a.natAbs with h|h
  · rw [max_eq_right h]
    have h0 := hh 0
    simpa [coeff_zero_eq_eval_zero, Int.natAbs_mul, Int.natAbs_pow] using h0
  · rw [max_eq_left h, one_pow, one_mul]
    have h2 := hh ((X - C a)^2 * C c).natDegree
    change ((X - C a)^2 * C c).leadingCoeff.natAbs ≤ H at h2
    rw [leadingCoeff_mul, leadingCoeff_pow,
      (monic_X_sub_C a).leadingCoeff, leadingCoeff_C, one_pow, one_mul] at h2
    exact h2

private def factorDegrees (k : ℕ) : Finset ℕ := if k = 2 then {0} else Icc 1 (k/2)

private def assemble (k : ℕ) (p : ℤ[X] × ℤ[X]) :=
  if k = 2 then (X - p.1)^2 * p.2 else p.1^2 * p.2

/-- The covering by pairs of factors. Inclusion suffices, since a polynomial
can have several repeated factors. -/
private theorem repeated_subset {k H : ℕ} (hk : 2 ≤ k) :
    repeatedFamily k H ⊆
      (factorDegrees k).biUnion (fun r => factors r (k-2) (heightConstant k * H) (assemble k)) := by
  intro f hf
  obtain ⟨hf, hbad⟩ := mem_filter.mp hf
  obtain ⟨hd, hh, hi⟩ := mem_family.mp hf
  have hf0 : f ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hd
    omega
  by_cases hk2 : k = 2
  · subst hk2
    obtain ⟨a,c,he⟩ := quadratic_factor hd hi hbad
    subst f
    have hbound := (quadratic_height hh).trans
      (Nat.le_mul_of_pos_left H (show 0 < heightConstant 2 by decide))
    refine mem_biUnion.mpr ⟨0, by simp [factorDegrees], ?_⟩
    have hmem := mem_factors (r := 0) (l := 2-2) (assemble 2)
      (by simp : (C a).natDegree ≤ 0) (by simp)
      (right_ne_zero_of_mul hf0) hbound
    simpa [assemble] using hmem
  · obtain ⟨g, u, hg, he⟩ := repeated_factor hf0 hbad
    subst f
    have hu0 := right_ne_zero_of_mul hf0
    have hg0 : g ≠ 0 := by
      intro hz
      simp [hz] at hf0
    have hbound := gelfond_sq_mul hg0 hu0 hd hh
    have hdeg := hd
    rw [natDegree_mul (pow_ne_zero 2 hg0) hu0, natDegree_pow] at hdeg
    have hr : g.natDegree ∈ factorDegrees k := by
      rw [factorDegrees, ite_eq_right hk2, mem_Icc]
      omega
    refine mem_biUnion.mpr ⟨g.natDegree, hr, ?_⟩
    have hu : u.natDegree ≤ k-2 := by omega
    have hmem := mem_factors (B := heightConstant k * H) (assemble k)
      (le_refl g.natDegree) hu hu0 (by rw [max_eq_right (height_pos hg0)]; exact hbound)
    simpa [assemble, hk2] using hmem

def countingConstant (k : ℕ) : ℝ :=
  ∑ r ∈ factorDegrees k, 3 * (r + 1 : ℝ) * 3^r *
    (3 * (heightConstant k : ℝ))^(k-1) * squareSum

theorem countingConstant_nonneg (k : ℕ) : 0 ≤ countingConstant k := by
  have := squareSum_nonneg
  apply sum_nonneg
  intro r hr
  positivity

/-- The exceptional set has cardinality O_k(H^(k−1)), including when k = 2. -/
theorem card_repeated_le {k : ℕ} (hk : 2 ≤ k) (H : ℕ) :
    ((repeatedFamily k H).card : ℝ) ≤ countingConstant k * (H : ℝ)^(k-1) := by
  apply (Nat.cast_le.mpr (card_le_card (repeated_subset (H := H) hk))).trans
  apply (Nat.cast_le.mpr (card_biUnion_le)).trans
  rw [Nat.cast_sum, countingConstant, sum_mul]
  refine sum_le_sum fun r hmem => ?_
  have hr : r + 2 ≤ 2*(k-2+1) := by
    unfold factorDegrees at hmem
    split at hmem
    · rw [mem_singleton] at hmem
      omega
    · rw [mem_Icc] at hmem
      omega
  apply (card_factors_le (assemble k) hr).trans
  rw [show k-2+1 = k-1 by omega, Nat.cast_mul, ← mul_assoc (3 : ℝ) (heightConstant k : ℝ), mul_pow]
  exact le_of_eq (by ring)

/-- The ratio of the squarefree count to the full intersective count. -/
def squarefreeProportion (k H : ℕ) : ℝ :=
  ((simpleFamily k H).card : ℝ) / (family k H).card

/-- Theorem 3 with the constant and the height threshold made explicit. -/
theorem squarefree_proportion_bound {k H : ℕ} (hk : 2 ≤ k) (hH : 1 ≤ H) :
    |squarefreeProportion k H - 1| ≤ countingConstant k / H := by
  have hH' : (0 : ℝ) < H := by positivity
  have hl : (H : ℝ)^k ≤ (family k H).card := by
    exact_mod_cast (card_family_lower (H := H) (by omega : 1 ≤ k))
  have hd : 0 < ((family k H).card : ℝ) := (pow_pos hH' k).trans_le hl
  have he : ((simpleFamily k H).card : ℝ) + (repeatedFamily k H).card =
      (family k H).card := by exact_mod_cast card_partition k H
  have ha : squarefreeProportion k H - 1 =
      - (((repeatedFamily k H).card : ℝ) / (family k H).card) := by
    unfold squarefreeProportion
    field_simp
    linarith
  rw [ha, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ hd hH']
  calc
    _ ≤ countingConstant k * (H : ℝ)^(k-1) * H :=
      mul_le_mul_of_nonneg_right (card_repeated_le hk H) hH'.le
    _ = countingConstant k * (H : ℝ)^k := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (countingConstant_nonneg k)

/-- Theorem 3 in the paper's asymptotic notation, as the integral height tends to infinity. -/
theorem theorem3 (k : ℕ) (hk : 2 ≤ k) :
    (fun H : ℕ => squarefreeProportion k H - 1) =O[atTop] (fun H : ℕ => 1 / (H : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (countingConstant k)
  filter_upwards [eventually_ge_atTop 1] with H hH
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / H),
    ← mul_div_assoc, mul_one] using squarefree_proportion_bound hk hH

/-- Integer coefficients make rounding the height threshold down exact. -/
theorem heightLE_floor_iff {H : ℝ} (hH : 0 ≤ H) (f : ℤ[X]) :
    HeightLE f ⌊H⌋₊ ↔ ∀ i, |(f.coeff i : ℝ)| ≤ H := by
  simp only [HeightLE, Nat.le_floor_iff hH, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- The same asymptotic for arbitrary real height thresholds. -/
theorem theorem3_real (k : ℕ) (hk : 2 ≤ k) :
    (fun H : ℝ => squarefreeProportion k ⌊H⌋₊ - 1) =O[atTop] (fun H : ℝ => 1 / H) := by
  apply Asymptotics.IsBigO.of_bound (2 * countingConstant k)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with H hH
  have hH' : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by simp; linarith)
  have h1 : (1 : ℝ) ≤ ⌊H⌋₊ := by exact_mod_cast hH'
  have hl : H ≤ 2 * (⌊H⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one H]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1/H), ← mul_div_assoc, mul_one]
  apply (squarefree_proportion_bound hk hH').trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ countingConstant k * (2 * ⌊H⌋₊) :=
      mul_le_mul_of_nonneg_left hl (countingConstant_nonneg k)
    _ = _ := by ring

end Intersective.Counting
