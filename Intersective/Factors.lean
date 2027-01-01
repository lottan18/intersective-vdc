import Intersective.CountingDefs
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.FieldTheory.Perfect

/-! §3 and §8. Integral factorization and the rational repeated root of a quadratic. -/
open Polynomial Filter Topology
open scoped nonZeroDivisors
namespace Intersective.Counting

/-- §3. Compactness gives a p-adic root from the solutions modulo all p-powers. -/
theorem padic_root {f : ℤ[X]} (hi : IsIntersective f) (p : ℕ) [hp : Fact p.Prime] :
    ∃ z : ℤ_[p], aeval z f = 0 := by
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set ℤ_[p]).Nonempty) (f.continuous_aeval.norm.continuousOn)
  refine ⟨z, norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (p : ℝ)⁻¹) (inv_lt_one_of_one_lt₀ h1))
  filter_upwards with n
  obtain ⟨x, hx⟩ := hi (p^n) (pow_pos hp.out.pos _)
  refine le_trans (hz (Set.mem_univ (x : ℤ_[p]))) ?_
  change ‖aeval (x : ℤ_[p]) f‖ ≤ _
  have he : aeval (x : ℤ_[p]) f = ((f.eval x : ℤ) : ℤ_[p]) := by
    simp [aeval_def, eval₂_eq_eval_map]
  rw [he, inv_pow, ← zpow_natCast, ← zpow_neg, PadicInt.norm_int_le_pow_iff_dvd]
  exact_mod_cast hx

/-- §8. Clear denominators on a repeated factor over ℚ and use Gauss's lemma. -/
theorem repeated_factor {f : ℤ[X]} (hf : f ≠ 0) (hbad : ¬IsSimple f) :
    ∃ g u : ℤ[X], 1 ≤ g.natDegree ∧ f = g^2*u := by
  have hq : ¬Squarefree (f.map (Int.castRingHom ℚ)) := by
    intro hs
    apply hbad
    have h := (PerfectField.separable_iff_squarefree.mpr hs).map (f := Rat.castHom ℂ)
    rw [Polynomial.map_map, show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from Subsingleton.elim ..] at h
    exact h
  unfold Squarefree at hq
  push Not at hq
  obtain ⟨b, hb, hbu⟩ := hq
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hf
    exact (Polynomial.map_injective (Int.castRingHom ℚ) (by exact Int.cast_injective)).eq_iff.mp (by simpa using hb)
  let v := IsLocalization.integerNormalization ℤ⁰ b
  obtain ⟨c,hc,hv⟩ := IsLocalization.integerNormalization_spec ℤ⁰ b
  have hvd : v.map (Int.castRingHom ℚ) ∣ b := by
    change v.map (algebraMap ℤ ℚ) ∣ b
    change v.map (algebraMap ℤ ℚ) = c • b at hv
    rw [hv, ← algebraMap_smul ℚ c b, ← C_mul']
    have hunit : IsUnit (C (algebraMap ℤ ℚ c) : ℚ[X]) :=
      (isUnit_iff_ne_zero.mpr (show algebraMap ℤ ℚ c ≠ 0 by
        simpa using (nonZeroDivisors.ne_zero hc))).map C
    obtain ⟨e, he⟩ := hunit
    rw [← he]
    exact ⟨↑e⁻¹, by rw [mul_comm _ b, mul_assoc]; simp⟩
  have hgd := (Polynomial.map_dvd (Int.castRingHom ℚ) v.primPart_dvd).trans hvd
  have hgg : v.primPart * v.primPart ∣ f := by
    apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (v.isPrimitive_primPart.mul v.isPrimitive_primPart)).mpr
    rw [Polynomial.map_mul]
    exact (mul_dvd_mul hgd hgd).trans hb
  obtain ⟨u,hu⟩ := hgg
  refine ⟨v.primPart,u,?_,by rw [sq]; exact hu⟩
  by_contra! h
  have he := eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp h)
  have hunit := isPrimitive_iff_isUnit_of_C_dvd.mp v.isPrimitive_primPart _
    (dvd_of_eq he.symm)
  exact hbu (isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := ℤ)
    hb0 (he.symm ▸ hunit.map C))

/-- A rational number integral in every ℤ_p is an integer, in denominator form. -/
theorem integral_linear_root {a b : ℤ}
    (h : ∀ p : ℕ, ∀ [Fact p.Prime], ∃ z : ℤ_[p], (a : ℤ_[p]) * z + b = 0) : a ∣ b := by
  rw [← Int.natAbs_dvd_natAbs, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := h p
  have ha : (p : ℤ)^k ∣ a := by
    rw [← Int.natAbs_dvd_natAbs]; simpa using hpk
  have hb : (p : ℤ)^k ∣ b := by
    rw [← PadicInt.norm_int_le_pow_iff_dvd]
    have hnorm := (PadicInt.norm_int_le_pow_iff_dvd (p := p) (n := k)).mpr ha
    rw [show (b : ℤ_[p]) = -((a : ℤ_[p]) * z) by linear_combination hz, norm_neg]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) z.norm_le_one).trans hnorm)
  simpa using (Int.natAbs_dvd_natAbs.mpr hb)

/-- The exceptional quadratic case in Theorem 3. -/
theorem quadratic_factor {f : ℤ[X]} (hdeg : f.natDegree = 2)
    (hi : IsIntersective f) (hbad : ¬IsSimple f) :
    ∃ a c : ℤ, f = (X - C a)^2 * C c := by
  have hf : f ≠ 0 := by intro he; simp [he] at hdeg
  obtain ⟨g,u,hg,hfgu⟩ := repeated_factor hf hbad
  have hne : g^2*u ≠ 0 := hfgu ▸ hf
  rw [hfgu, natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    natDegree_pow] at hdeg
  obtain ⟨a,ha,b,hg'⟩ := natDegree_eq_one.mp (show g.natDegree = 1 by omega)
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (show u.natDegree = 0 by omega)
  rw [← hg', ← hc] at hfgu
  have hc0 : c ≠ 0 := by intro he; simp [he] at hfgu; contradiction
  have hab : a ∣ b := by
    apply integral_linear_root
    intro p hp
    obtain ⟨z,hz⟩ := padic_root hi p
    rw [hfgu] at hz
    refine ⟨z, ?_⟩
    simpa [hc0] using hz
  obtain ⟨t,rfl⟩ := hab
  refine ⟨-t,a^2*c,?_⟩
  rw [hfgu, map_mul, map_neg, map_mul, map_pow]
  ring

end Intersective.Counting
