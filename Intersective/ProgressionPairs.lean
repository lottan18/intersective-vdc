import Intersective.Progression
import Intersective.ReductionLocal
import Intersective.PairDefs
import Mathlib.Algebra.Polynomial.Taylor

/-!
## §7. The nonsingular pairs modulo p at j = 1

Each pair yields conjugate sums. Only the modulus p survives, where
the average is the finite-field average in Appendix E times p.
-/
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Intersective
variable {p : ℕ} [hp : Fact p.Prime]

lemma LinearPhase.change_center {F : ℤ_[p][X]} {d : ℕ} {c c' : ℤ_[p]}
    (hf : LinearPhase F d c) (hc : (p : ℤ_[p]) ^ d ∣ c - c') : LinearPhase F d c' := by
  obtain ⟨w,b,R,hb,he⟩ := hf
  obtain ⟨t,ht⟩ := hc
  refine ⟨t+w,b,R,hb,?_⟩
  rw [he, show c = (p : ℤ_[p])^d*t + c' from sub_eq_iff_eq_add.mp ht, map_add, map_add, map_mul]
  ring

/-- In a nonsingular residue class the linear coefficient is p h'(r)
and the remainder is divisible by p². -/
theorem simple_class (h : ℤ[X]) (r : ℤ_[p]) (hd : IsUnit (aeval r h.derivative)) :
    LinearPhase (progression h r p) 1 (aeval r h) := by
  obtain ⟨R,hR⟩ := exists_mul_sq_add_linear_part_eq_eval_add
    (h.map (algebraMap ℤ ℤ_[p][X])) (C r) (C (p : ℤ_[p]) * X)
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap] at hR
  have hc (f : ℤ[X]) : aeval (C r) f = C (aeval r f) :=
    aeval_algHom_apply C.toIntAlgHom r f
  refine ⟨0,aeval r h.derivative,R * X^2,hd,?_⟩
  unfold progression
  rw [← hR, hc, hc, map_zero, pow_one]
  ring

/-- Each pair in Cₚ gives conjugate sums for all prime powers. -/
theorem case_four_conjugate {h : ℤ[X]} {r s a : ℤ_[p]}
    (hpair : (PadicInt.toZMod r, PadicInt.toZMod s) ∈ pairSet (h.map (algebraMap ℤ (ZMod p))))
    (ha : IsUnit a) (m : ℕ) :
    completeSum (progression h r p) a m = conj (completeSum (progression h s p) a m) := by
  obtain ⟨he,hd⟩ := mem_pairSet_map.mp hpair
  simp only [← reduce_aeval] at he hd
  have hr := simple_class h r (unit_of_reduction_ne_zero (left_ne_zero_of_mul hd))
  have hs := simple_class h s (unit_of_reduction_ne_zero (right_ne_zero_of_mul hd))
  refine conjugate_progressions hr (hs.change_center ?_) ha m
  rw [pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← reduction_zero_iff,
    sub_neg_eq_add, map_add, add_comm]
  exact he

/-- Identify the standard character modulo p^1 with the one modulo p. -/
lemma char_mod_one (y : ℤ_[p]) :
    ZMod.stdAddChar (PadicInt.toZModPow 1 y) = ZMod.stdAddChar (PadicInt.toZMod y) := by
  let n := (PadicInt.toZMod y).val
  have hn : PadicInt.toZMod y = (n : ZMod p) := (ZMod.natCast_zmod_val _).symm
  have he : PadicInt.toZModPow 1 y = (n : ZMod (p^1)) := by
    rw [← map_natCast (PadicInt.toZModPow 1), ← sub_eq_zero, ← map_sub,
      ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one,
      ← PadicInt.norm_lt_one_iff_dvd, ← reduction_zero_iff, map_sub, map_natCast,
      hn, sub_self]
  rw [he,hn,ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,ZMod.toCircle_natCast,
    ZMod.toCircle_natCast,pow_one]

theorem case_four_sum {h : ℤ[X]} {r a : ℤ_[p]}
    (hd : aeval (PadicInt.toZMod r) h.derivative ≠ 0)
    (ha : IsUnit a) (m : ℕ) (hm : 1 ≤ m) :
    completeSum (progression h r p) a m =
      if m = 1 then (p : ℂ) * ZMod.stdAddChar
        (PadicInt.toZMod a * aeval (PadicInt.toZMod r) h) else 0 := by
  rw [← reduce_aeval] at hd
  rw [progression_sum (simple_class h r (unit_of_reduction_ne_zero hd)) ha]
  rcases eq_or_lt_of_le hm with rfl|hlt
  · rw [ite_eq_left le_rfl, ite_eq_left rfl, pow_one, char_mod_one, map_mul, reduce_aeval]
  · rw [ite_eq_right hlt.not_ge, ite_eq_right hlt.ne']

/-- The averaged first sum for the pair curve. Nonemptiness and cancellation
in the remaining finite-field average are separate questions. -/
theorem case_four_average (h : ℤ[X]) {a : ℤ_[p]} (ha : IsUnit a) (m : ℕ) (hm : 1 ≤ m) :
    let H := h.map (algebraMap ℤ (ZMod p))
    (∑ z ∈ pairSet H, completeSum (progression h (z.1.val : ℤ_[p]) p) a m) /
      (pairSet H).card = if m = 1 then
      (p : ℂ) * pairAverage H (PadicInt.toZMod a) else 0 := by
  let H := h.map (algebraMap ℤ (ZMod p))
  have he (z : ZMod p × ZMod p) (hz : z ∈ pairSet H) :
      completeSum (progression h (z.1.val : ℤ_[p]) p) a m =
        if m = 1 then (p : ℂ) * ZMod.stdAddChar (PadicInt.toZMod a * H.eval z.1) else 0 := by
    have hd := left_ne_zero_of_mul (mem_pairSet_map.mp hz).2
    have hx : PadicInt.toZMod (z.1.val : ℤ_[p]) = z.1 := by simp
    rw [case_four_sum (by rwa [hx]) ha m hm, hx, ← eval_map_algebraMap]
  dsimp only
  rw [sum_congr rfl he]
  by_cases heq : m = 1
  · simp only [heq, ite_true, ← mul_sum, pairAverage, mul_div_assoc, H]
  · simp [heq]

end Intersective
