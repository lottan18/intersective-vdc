import Intersective.QuasiCRTDefs

/-! # Section 5. Compatible progressions through the roots

The roots chosen in the p-adic rings determine both the residue classes
of the progressions and the centers of the local complete sums.
-/

noncomputable section
open Polynomial Finset PadicInt
namespace Intersective

variable (h : ℤ[X]) (hi : Counting.IsIntersective h)

/-- Reduction at any prime, including primes not dividing v. -/
theorem quasiResidue_mod {v : ℕ} (hv : 0 < v) (p : ℕ) [hp : Fact p.Prime] :
    (quasiResidue h hi v : ZMod (p ^ v.factorization p)) =
      toZModPow (v.factorization p) (quasiRoot h hi p) := by
  by_cases hpv : p ∣ v
  · let : NeZero v := ⟨hv.ne'⟩
    let i : v.primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp.out,hpv,hv.ne'⟩⟩
    let φ := ZMod.equivPi v hv.ne'
    have he : φ (quasiResidue h hi v : ZMod v) = quasiTuple h hi v := by
      rw [quasiResidue, dite_eq_left hv.ne', ZMod.natCast_zmod_val]
      exact φ.apply_symm_apply _
    rw [map_natCast] at he
    exact congrFun he i
  · rw [Nat.factorization_eq_zero_of_not_dvd hpv]
    let : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _

/-- The exact p-power congruence needed in the translation lemma. -/
theorem quasiResidue_padic {v : ℕ} (hv : 0 < v) (p : ℕ) [Fact p.Prime] :
    (p : ℤ_[p]) ^ v.factorization p ∣ quasiRoot h hi p - quasiResidue h hi v := by
  rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
    sub_eq_zero, quasiResidue_mod h hi hv p]

/-- The representative in the interval [0,v) is unique. -/
theorem quasiResidue_unique {v r : ℕ} (hr : r < v)
    (hcong : ∀ p : ℕ, ∀ [Fact p.Prime], p ∣ v →
      (r : ZMod (p ^ v.factorization p)) = toZModPow _ (quasiRoot h hi p)) :
    r = quasiResidue h hi v := by
  have hv : 0 < v := lt_of_le_of_lt (Nat.zero_le _) hr
  have he : (r : ZMod v) = quasiResidue h hi v := by
    apply (ZMod.equivPi v hv.ne').injective
    rw [map_natCast, map_natCast]
    funext p
    have hpf := Nat.mem_primeFactors.mp p.property
    let : Fact p.val.Prime := ⟨hpf.1⟩
    exact (hcong p.val hpf.2.1).trans (quasiResidue_mod h hi hv p.val).symm
  simpa only [ZMod.val_natCast_of_lt hr, ZMod.val_natCast_of_lt (quasiResidue_lt h hi hv)]
    using congrArg ZMod.val he

/-- The classes at v and at any divisor d agree modulo d. -/
theorem quasiResidue_coherent {v d : ℕ} (hv : 0 < v) (hd : d ∣ v) :
    quasiResidue h hi v ≡ quasiResidue h hi d [MOD d] := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hv
  rw [← ZMod.natCast_eq_natCast_iff]
  apply (ZMod.equivPi d hd0.ne').injective
  rw [map_natCast, map_natCast]
  funext p
  have hpf := Nat.mem_primeFactors.mp p.property
  let : Fact p.val.Prime := ⟨hpf.1⟩
  have hj := (Nat.factorization_le_iff_dvd hd0.ne' hv.ne').mpr hd p.val
  change (quasiResidue h hi v : ZMod (p.val ^ d.factorization p.val)) = quasiResidue h hi d
  rw [quasiResidue_mod h hi hd0 p.val, ← zmod_cast_comp_toZModPow _ _ hj,
    RingHom.comp_apply, ← quasiResidue_mod h hi hv p.val, map_natCast]

/-- Vanishing at the chosen residue. -/
theorem quasiResidue_eval {v : ℕ} (hv : 0 < v) :
    aeval (quasiResidue h hi v : ZMod v) h = 0 := by
  apply (ZMod.equivPi v hv.ne').injective
  funext p
  let φ := (Pi.evalRingHom _ p).comp (ZMod.equivPi v hv.ne').toRingHom
  let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  change φ (aeval (quasiResidue h hi v : ZMod v) h) = φ 0
  have eval_map (x : ZMod v) : φ (aeval x h) = aeval (φ x) h :=
    (aeval_algHom_apply φ.toIntAlgHom x h).symm
  rw [eval_map, map_zero, map_natCast]
  change aeval (quasiResidue h hi v : ZMod (p.val ^ v.factorization p.val)) h = 0
  rw [quasiResidue_mod h hi hv p.val]
  let π := toZModPow (p := p.val) (v.factorization p.val)
  exact (aeval_algHom_apply π.toIntAlgHom (quasiRoot h hi p.val) h).trans
    (by rw [quasiRoot_eval, map_zero])

/-- Every integer on the progression gives a multiple of v. -/
theorem quasiResidue_dvd {v : ℕ} (hv : 0 < v) (x : ℤ) :
    (v : ℤ) ∣ h.eval ((quasiResidue h hi v : ℤ) + v * x) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let n := (quasiResidue h hi v : ℤ) + v*x
  have he : (n : ZMod v) = quasiResidue h hi v := by simp [n]
  exact (aeval_algebraMap_apply_eq_algebraMap_eval (A := ZMod v) n h).symm.trans
    ((congrArg (fun y : ZMod v => aeval y h) he).trans (quasiResidue_eval h hi hv))

end Intersective
