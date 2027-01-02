import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.ZMod.QuotientRing

/-! # Additive characters in Chinese remainder coordinates

A reduced numerator induces a faithful character on the additive cyclic
group. Its restriction to each factor is again faithful, so the local
numerator is coprime to its modulus. This formulation works for any
specified decomposition, including both exact prime powers and the
factorization of a squarefree denominator into primes.
-/

noncomputable section
open Finset
namespace Intersective

private theorem char_sum {ι R : Type*} [AddCommGroup R] (ψ : AddChar R ℂ)
    (s : Finset ι) (x : ι → R) : ψ (∑ i ∈ s, x i) = ∏ i ∈ s, ψ (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- A faithful additive character of a finite cyclic ring is given by a
coprime numerator. -/
theorem crtLocalCharacter {n : ℕ} [NeZero n] (ψ : AddChar (ZMod n) ℂ)
    (hi : Function.Injective ψ) :
    ∃ a : ℕ, a.Coprime n ∧ ∀ x, ψ x = ZMod.stdAddChar ((a : ZMod n) * x) := by
  have hb : Function.Bijective (ZMod.stdAddChar (N := n)).mulShift := by
    rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
    refine ⟨?_, rfl⟩
    intro x y h
    exact ZMod.injective_stdAddChar (by
      simpa only [AddChar.mulShift_apply, mul_one] using DFunLike.congr_fun h 1)
  obtain ⟨u, hu⟩ := hb.2 ψ
  have he (x : ZMod n) : ψ x = ZMod.stdAddChar (u * x) :=
    (DFunLike.congr_fun hu x).symm
  have hinj : Function.Injective (fun x : ZMod n => u * x) := by
    intro x y h
    apply hi
    rw [he, he]
    exact congrArg _ h
  refine ⟨u.val, ?_, fun x => by rw [ZMod.natCast_zmod_val, he]⟩
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val, isUnit_iff_exists_inv]
  exact Finite.surjective_of_injective hinj 1

/-- Equation (4.10) as an identity of additive characters. -/
theorem crtCharacter {ι : Type} [Fintype ι] (m : ι → ℕ) [∀ i, NeZero (m i)]
    {q : ℕ} [NeZero q] (φ : ZMod q ≃+* (∀ i, ZMod (m i)))
    (a : ℤ) (ha : a.natAbs.Coprime q) :
    ∃ A : ι → ℕ, (∀ i, (A i).Coprime (m i)) ∧ ∀ x : ZMod q,
      ZMod.stdAddChar ((a : ZMod q) * x) =
        ∏ i, ZMod.stdAddChar ((A i : ZMod (m i)) * φ x i) := by
  classical
  have hu : IsUnit (a : ZMod q) := by
    have hv := (ZMod.isUnit_iff_coprime _ _).mpr ha
    rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with he | he
    · have he' := congrArg (fun t : ℤ => (t : ZMod q)) he
      simp only [Int.cast_natCast] at he'
      rw [he']
      exact hv
    · have he' := congrArg (fun t : ℤ => (t : ZMod q)) he
      simp only [Int.cast_neg, Int.cast_natCast] at he'
      rw [he']
      exact hv.neg
  let ψ := (ZMod.stdAddChar.mulShift (a : ZMod q)).compAddMonoidHom φ.symm.toAddMonoidHom
  have hψ : Function.Injective ψ :=
    ZMod.injective_stdAddChar.comp (hu.mul_right_injective.comp φ.symm.injective)
  let ψi (i : ι) : AddChar (ZMod (m i)) ℂ :=
    ψ.compAddMonoidHom (AddMonoidHom.single (fun i => ZMod (m i)) i)
  have hψi (i : ι) : Function.Injective (ψi i) := hψ.comp (Pi.single_injective (M := fun i => ZMod (m i)) i)
  choose A hA hres using fun i => crtLocalCharacter (ψi i) (hψi i)
  refine ⟨A, hA, fun x => ?_⟩
  calc
    _ = ψ (φ x) := by
      change _ = ZMod.stdAddChar ((a : ZMod q) * φ.symm (φ x))
      rw [φ.symm_apply_apply]
    _ = ψ (∑ i, Pi.single i (φ x i)) := by rw [univ_sum_single]
    _ = ∏ i, ψ (Pi.single i (φ x i)) := char_sum _ _ _
    _ = _ := prod_congr rfl fun i _ => hres i _

end Intersective
