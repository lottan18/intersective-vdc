import Intersective.ReductionDefs
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
## Appendix F. The exceptional primes for an integral polynomial

Take one irreducible factor of the primitive part at a time. Over ℚ it
is coprime to its derivative and to the complementary factor with its
full multiplicity removed. Clearing the two Bézout identities gives
finitely many exceptional primes.
-/

open Polynomial Filter
open scoped nonZeroDivisors
namespace Intersective

/-- Clear the denominators of both Bézout coefficients, leaving a
nonzero integer on the right. -/
theorem integer_bezout {f g : ℤ[X]}
    (hc : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ A B : ℤ[X], A * f + B * g = C d := by
  obtain ⟨a,b,hab⟩ := hc
  let A := IsLocalization.integerNormalization ℤ⁰ a
  let B := IsLocalization.integerNormalization ℤ⁰ b
  obtain ⟨u,hu,hA⟩ := IsLocalization.integerNormalization_spec ℤ⁰ a
  obtain ⟨v,hv,hB⟩ := IsLocalization.integerNormalization_spec ℤ⁰ b
  rw [← algebraMap_smul ℚ u a, ← C_mul'] at hA
  rw [← algebraMap_smul ℚ v b, ← C_mul'] at hB
  refine ⟨u * v, mul_ne_zero (nonZeroDivisors.ne_zero hu) (nonZeroDivisors.ne_zero hv),
    C v * A, C u * B, ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (by exact Int.cast_injective)
  change a * f.map (algebraMap ℤ ℚ) + b * g.map (algebraMap ℤ ℚ) = 1 at hab
  simp only [A, B, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    hA, hB, map_mul]
  linear_combination C (algebraMap ℤ ℚ u) * C (algebraMap ℤ ℚ v) * hab

theorem eventually_int_nonzero {d : ℤ} (hd : d ≠ 0) :
    ∀ᶠ p : ℕ in atTop, (d : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop d.natAbs] with p hp
  intro he
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have : p ∣ d.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdiv
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) this)

/-- For all sufficiently large p, coprime rational polynomials with
integral coefficients have no common root modulo p. -/
theorem eventually_no_common_root {f g : ℤ[X]}
    (hc : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    ∀ᶠ p : ℕ in atTop, ∀ x : ZMod p, aeval x f = 0 → aeval x g ≠ 0 := by
  obtain ⟨d,hd,A,B,he⟩ := integer_bezout hc
  filter_upwards [eventually_int_nonzero hd] with p hp
  intro x hf hg
  have hz := congrArg (aeval x) he
  apply hp
  simpa [hf, hg] using hz.symm

/-- Extract an irreducible factor of the primitive part to its full
multiplicity. Its image over ℚ stays irreducible by Gauss's lemma. -/
theorem split_primitive_factor {h : ℤ[X]} (hh : 0 < h.natDegree) :
    ∃ (g u : ℤ[X]) (r : ℕ), 0 < r ∧ h = g^r * u ∧
      u.natDegree < h.natDegree ∧ Irreducible (g.map (Int.castRingHom ℚ)) ∧
      IsCoprime (g.map (Int.castRingHom ℚ)) (u.map (Int.castRingHom ℚ)) := by
  have hn : h ≠ 0 := by intro he; simp [he] at hh
  obtain ⟨g,hg,hgd⟩ := exists_irreducible_of_natDegree_pos
    (show 0 < h.primPart.natDegree by rwa [natDegree_primPart])
  have hp := isPrimitive_of_dvd h.isPrimitive_primPart hgd
  have hq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp hg
  have hgpos := hq.natDegree_pos
  rw [natDegree_map_eq_of_injective (by exact Int.cast_injective)] at hgpos
  have hm := FiniteMultiplicity.of_not_isUnit hg.not_isUnit hn
  obtain ⟨u,hu,hnd⟩ := hm.exists_eq_pow_mul_and_not_dvd
  have hr := multiplicity_pos_of_dvd (hgd.trans h.primPart_dvd) hm
  refine ⟨g,u,multiplicity g h,hr,hu,?_,hq,?_⟩
  · have h0 : g ^ multiplicity g h * u ≠ 0 := hu ▸ hn
    have hdeg := congrArg natDegree hu
    rw [natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), natDegree_pow] at hdeg
    have := Nat.mul_pos hr hgpos
    omega
  · exact (hq.isCoprime_or_dvd _).resolve_right
      (mt (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp).mpr hnd)

end Intersective
