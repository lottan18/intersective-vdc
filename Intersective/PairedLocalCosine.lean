import Intersective.PairedLocalTransition

/-! # The cosine identity and bounds for the monomial average -/

noncomputable section
open Polynomial Finset Real
open scoped ComplexConjugate
namespace Intersective.Paired.Perturbation
variable {p : ℕ} [hp : Fact p.Prime] {h : ℤ[X]}

private theorem monomial_re (b t : ZMod p) (r : ℕ) :
    (ZMod.stdAddChar (b*t^r)).re = cos (2 * π * (b.val : ℝ) * (t.val:ℝ)^r / p) := by
  have he : ZMod.stdAddChar (b*t^r) =
      Complex.exp (↑(2 * π * (b.val : ℝ) * (t.val:ℝ)^r / p) * Complex.I) := by
    conv_lhs =>
      rw [show b*t^r = ((b.val*t.val^r : ℕ) : ZMod p) by simp,
        ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
    push_cast
    congr 1
    ring
  rw [he,Complex.exp_ofReal_mul_I_re]

/-- Both orders are included in the average, so its normalized value
is the mean of the cosines. The least positive representatives of the
units range from 1 to p−1. -/
theorem cosine_transition (D : Perturbation h p)
    {n a m : ℕ} (hn : 0 < n + D.e) (ha : IsUnit (a : ℤ_[p]))
    (hl : h.natDegree < p) (hm : m = D.threshold n + 1) :
    ∃ b : ZMod p, b ≠ 0 ∧
      ‖(D.column n).average h p a m‖ / (p:ℝ)^m =
        |(1 / ((p:ℝ)-1)) * ∑ t : (ZMod p)ˣ,
          cos (2 * π * (b.val:ℝ) * ((t:ZMod p).val:ℝ)^(D.k*D.l) / p)| ∧
      ‖(D.column n).average h p a m‖ / (p:ℝ)^m ≤
        ((((D.k*D.l:ℕ):ℝ)-1) * √p + 1) / ((p:ℝ)-1) ∧
      ((((D.k*D.l:ℕ):ℝ)-1) * √p + 1) / ((p:ℝ)-1) ≤ 2 * (h.natDegree:ℝ)^2 / √p := by
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.out.pos
  obtain ⟨b,hb,ht⟩ := D.at_transition hn ha hl hm
  refine ⟨b,hb,?_,(div_le_iff₀ (by positivity)).mpr (D.transition_bound hn ha hl hm),
    monomial_estimate D.degree_le⟩
  let z := ∑ t : (ZMod p)ˣ, ZMod.stdAddChar (b * (t:ZMod p)^(D.k*D.l))
  have hz : D.total n a m = (p:ℂ)^m * z := by
    unfold total z
    simp only [ht,mul_sum]
  have hcos : (D.column n).average h p a m =
      (p:ℂ)^m * ((1 / ((p:ℝ)-1) * z.re : ℝ) : ℂ) := by
    rw [D.average hn ha, hz,map_mul,map_pow,Complex.conj_natCast,← mul_add,Complex.add_conj]
    push_cast
    have hp1 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.out.one_lt.ne')
    field_simp
  rw [hcos,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    mul_div_cancel_left₀ _ (by positivity)]
  simp only [z,Complex.re_sum,monomial_re]

end Intersective.Paired.Perturbation
