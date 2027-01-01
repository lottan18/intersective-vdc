import Intersective.QuasiProgression

/-! # Sections 6 and 7. Translating progressions and shifting the weights -/

noncomputable section
open Polynomial Finset PadicInt
namespace Intersective

section Translation
variable {p : ℕ} [Fact p.Prime]

/-- The value of a progression polynomial after reduction modulo p^m. -/
theorem progression_eval (h : ℤ[X]) (r v : ℤ_[p]) (m : ℕ) (x : ZMod (p^m)) :
    eval x ((progression h r v).map (toZModPow m)) =
      aeval (toZModPow m r + toZModPow m v * x) h := by
  let φ := eval₂RingHom (toZModPow m) x
  have he : aeval (φ (C r + C v * X)) h = φ (aeval (C r + C v * X) h) :=
    aeval_algHom_apply φ.toIntAlgHom _ _
  have hφ : φ (C r + C v * X) = toZModPow m r + toZModPow m v * x := by
    change eval₂ (toZModPow m) x (C r + C v * X) = _
    simp
  rw [hφ] at he
  rw [eval_map]
  exact he.symm

/-- A translation and multiplication by a unit permute the residues.
This removes both the chosen representative and the unit part of the step. -/
theorem translate_progression (h : ℤ[X]) (r z u a : ℤ_[p]) (j m : ℕ)
    (hu : IsUnit u) (hz : (p : ℤ_[p])^j ∣ z - r) :
    completeSum (progression h r ((p : ℤ_[p])^j * u)) a m =
      completeSum (progression h z ((p : ℤ_[p])^j)) a m := by
  obtain ⟨w,hw⟩ := hz
  let φ := toZModPow (p := p) m
  let e := (hu.map φ).unit.mulLeft.trans (Equiv.subRight (φ w))
  unfold completeSum
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [progression_eval, progression_eval]
  have hφ := congrArg φ hw
  rw [map_sub, map_mul] at hφ
  have hex : e x = φ u * x - φ w := rfl
  rw [hex, map_mul φ]
  congr 4
  linear_combination -hφ

/-- Equation (localvalue), taking j to be the actual valuation of v. -/
theorem localvalue (h : ℤ[X]) (r z a : ℤ_[p]) {v : ℕ} (hv : v ≠ 0) (m : ℕ)
    (hz : (p : ℤ_[p])^(v.factorization p) ∣ z - r) :
    completeSum (progression h r v) a m =
      completeSum (progression h z ((p : ℤ_[p])^(v.factorization p))) a m := by
  let u := v / p ^ v.factorization p
  have hu : IsUnit (u : ℤ_[p]) := by
    by_contra hn
    have hc : ¬IsUnit ((u : ℤ) : ℤ_[p]) := by simpa using hn
    have hd := (norm_int_lt_one_iff_dvd (p := p) (u : ℤ)).mp (PadicInt.not_isUnit_iff.mp hc)
    exact Nat.not_dvd_ordCompl (Fact.out : p.Prime) hv (by exact_mod_cast hd)
  have he : (p : ℤ_[p])^(v.factorization p) * u = v := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self v p
  exact (congrArg (fun x => completeSum (progression h r x) a m) he.symm).trans
    (translate_progression h r z u a _ m hu hz)
end Translation

/-- The weight sequence in Section 7, with the first two coefficients equal to one. -/
def powerStar (p J : ℕ) (S : ℕ → ℂ) (σ : ℝ) : ℂ :=
  ∑ j ∈ range (J+2), (((p : ℝ)^(-σ * ((j-1 : ℕ) : ℝ)) : ℝ) : ℂ) * CompleteProduct.diff S j

/-- The first two weighted differences combine to S₁. The remaining
differences are exactly those of the shifted sequence. -/
theorem powerStar_eq (p J : ℕ) (S : ℕ → ℂ) (σ : ℝ) :
    powerStar p J S σ = quasiStar p J (fun j => S (j+1)) σ := by
  unfold powerStar quasiStar
  rw [sum_range_succ', sum_range_succ', sum_range_succ']
  simp only [CompleteProduct.diff, Nat.add_sub_cancel, Nat.zero_sub, Nat.cast_zero,
    mul_zero, Real.rpow_zero, Complex.ofReal_one, one_mul, Nat.zero_add]
  ring_nf
  simp

end Intersective
