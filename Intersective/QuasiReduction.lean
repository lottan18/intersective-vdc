import Intersective.Progression
import Intersective.Jet

/-! # Section 6. Local complete sums on a progression

We identify the sum on a progression with the one at its p-adic center,
then extract a common power of p from the phase.
-/

noncomputable section
open Finset Polynomial PadicInt
namespace Intersective

variable {p : ℕ} [Fact p.Prime]

/-- All residues have the same number of lifts. Translating the original
sum by a preimage of a residue proves this without choosing a transversal. -/
private theorem sum_under_reduction {n m : ℕ} [NeZero n] [NeZero m] (h : n ∣ m)
    (f : ZMod n → ℂ) :
    (n : ℂ) * ∑ x : ZMod m, f (ZMod.castHom h (ZMod n) x) =
      (m : ℂ) * ∑ y : ZMod n, f y := by
  let φ := ZMod.castHom h (ZMod n)
  have he (y : ZMod n) : ∑ x : ZMod m, f (φ x + y) = ∑ x : ZMod m, f (φ x) := by
    obtain ⟨a,rfl⟩ := ZMod.castHom_surjective h y
    simp_rw [show ZMod.castHom h (ZMod n) = φ from rfl, ← map_add]
    exact Equiv.sum_comp (Equiv.addRight a) (fun z => f (φ z))
  have he' (x : ZMod m) : ∑ y : ZMod n, f (φ x + y) = ∑ y : ZMod n, f y :=
    Equiv.sum_comp (Equiv.addLeft _) f
  have hs := sum_comm (f := fun y : ZMod n => fun x : ZMod m => f (φ x + y))
    (s := univ) (t := univ)
  simpa only [he, he', sum_const, card_univ, ZMod.card, nsmul_eq_mul] using hs

private theorem character_cancel {m t : ℕ} (ht : t ≤ m) (x : ZMod (p^m)) :
    ZMod.stdAddChar ((p : ZMod (p^m))^t * x) =
      ZMod.stdAddChar (ZMod.castHom (pow_dvd_pow p (Nat.sub_le m t)) (ZMod (p^(m-t))) x) := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  rw [show (p : ZMod (p^m))^t * (a : ZMod (p^m)) =
      (((p : ℤ)^t * a : ℤ) : ZMod (p^m)) by simp,
    ZMod.stdAddChar_coe, map_intCast (ZMod.castHom (pow_dvd_pow p (Nat.sub_le m t)) (ZMod (p^(m-t)))), ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hm : (p : ℂ)^m = (p : ℂ)^t * (p : ℂ)^(m-t) := by
    rw [← pow_add, Nat.add_sub_of_le ht]
  rw [hm]
  have hp : (p : ℂ) ≠ 0 := NeZero.ne _
  field_simp

/-- Dividing the phase and the modulus by p^t leaves p^t identical
copies of the reduced complete sum. -/
theorem completeSum_extract (G : ℤ_[p][X]) (a : ℤ_[p]) {m t : ℕ} (ht : t ≤ m) :
    completeSum (C ((p : ℤ_[p])^t) * G) a m =
      (p : ℂ)^t * completeSum G a (m-t) := by
  let φ := ZMod.castHom (pow_dvd_pow p (Nat.sub_le m t)) (ZMod (p^(m-t)))
  let f (y : ZMod (p^(m-t))) :=
    ZMod.stdAddChar (toZModPow (m-t) a * eval y (G.map (toZModPow (m-t))))
  have he : completeSum (C ((p : ℤ_[p])^t) * G) a m =
      ∑ x : ZMod (p^m), f (φ x) := by
    refine sum_congr rfl fun x _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, map_pow, map_natCast,
      mul_left_comm, character_cancel ht]
    have hc : φ.comp (toZModPow m) = toZModPow (m-t) := zmod_cast_comp_toZModPow _ _ (Nat.sub_le m t)
    unfold f
    change ZMod.stdAddChar (φ (_ * _)) = _
    rw [map_mul φ, ← eval_map_apply, Polynomial.map_map, hc]
    rw [← RingHom.comp_apply, hc]
  rw [he]
  apply mul_left_cancel₀ (NeZero.ne ((↑(p^(m-t) : ℕ)) : ℂ))
  rw [sum_under_reduction]
  rw [← mul_assoc, Nat.cast_pow, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel ht]
  rfl

/-- Once the content is divisible by the modulus, every term is one. -/
theorem completeSum_constant (G : ℤ_[p][X]) (a : ℤ_[p]) {m t : ℕ} (ht : m ≤ t) :
    completeSum (C ((p : ℤ_[p])^t) * G) a m = (p : ℂ)^m := by
  simp [completeSum, Polynomial.map_mul, primePow_zero ht,
    AddChar.map_zero_eq_one, ZMod.card]

end Intersective
