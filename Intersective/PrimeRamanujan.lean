import Intersective.PrimeResidues
import TauCeti.NumberTheory.CircleMethod.RamanujanSum

/-! # Section 10.1. The complete sum on a single progression

The two cases for a prime denominator arise already for arbitrary q
coprime to v or dividing v. In the first case the change of variable
x ↦ r + vx is a permutation. In the second case the phase is constant.
-/

noncomputable section
open Finset ArithmeticFunction
namespace Intersective.Shifted

variable {q v : ℕ} [NeZero q] [NeZero v]

/-- The complete sum before taking the average over ℛᵥ. -/
def progressionT (a : ℤ) (q : ℕ) [NeZero q] (r : ZMod v) : ℂ :=
  (v.totient : ℂ) / (↑(v*q).totient : ℂ) *
    ∑ x : ZMod q with (r.val + v*x.val).Coprime q,
      phase a q (((r.val + v*x.val : ℕ) : ZMod q) - 1)

theorem progressionT_of_dvd (a : ℤ) (hd : q ∣ v) (r : ZMod v) (hr : IsUnit r) :
    progressionT a q r = phase a q ((r.val : ZMod q) - 1) := by
  have hrq : r.val.Coprime q := by
    apply Nat.Coprime.of_dvd_right hd
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hr
  have he (x : ZMod q) : ((r.val + v*x.val : ℕ) : ZMod q) = r.val := by
    rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff v q).mpr hd, zero_mul, add_zero]
  have hc (x : ZMod q) : (r.val + v*x.val).Coprime q := by
    rw [← ZMod.isUnit_iff_coprime, he, ZMod.isUnit_iff_coprime]
    exact hrq
  have hv : (v.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos v)).ne'
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  unfold progressionT
  rw [filter_eq_self.mpr (fun x _ => hc x)]
  simp only [he,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [Nat.mul_comm v q, Nat.totient_mul_of_dvd hd, Nat.cast_mul]
  field_simp

theorem progressionT_of_coprime {a : ℤ} (ha : a.natAbs.Coprime q)
    (hvq : v.Coprime q) (r : ZMod v) :
    progressionT a q r =
      (moebius q : ℂ) / (q.totient : ℂ) * phase a q (-1) := by
  let f (x : ZMod q) : ZMod q := r.val + (v : ZMod q)*x
  have he (x : ZMod q) : ((r.val + v*x.val : ℕ) : ZMod q) = f x := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hi : Function.Injective f := by
    intro x y h
    exact ((ZMod.isUnit_iff_coprime v q).mpr hvq).mul_right_inj.mp (add_left_cancel h)
  have hb : Function.Bijective f := (Finite.injective_iff_bijective).mp hi
  have hsum : (∑ x : ZMod q with (r.val + v*x.val).Coprime q,
        phase a q (((r.val + v*x.val : ℕ) : ZMod q) - 1)) =
      TauCeti.ramanujanSum q a * phase a q (-1) := by
    rw [TauCeti.ramanujanSum_eq_sum_isUnit, sum_mul, sum_filter, sum_filter]
    refine Fintype.sum_equiv (Equiv.ofBijective f hb) _ _ fun x => ?_
    simp only [Equiv.ofBijective_apply, ← ZMod.isUnit_iff_coprime, he]
    split
    · rw [phase_eq, sub_eq_add_neg, mul_add, AddChar.map_add_eq_mul, phase_eq,
        ZMod.stdAddChar_apply]
    · rfl
  have hg : Int.gcd a (q : ℤ) = 1 := by simpa [Int.gcd, Nat.Coprime] using ha
  have hv : (v.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos v)).ne'
  rw [progressionT, hsum, TauCeti.ramanujanSum_of_gcd_eq_one hg, Nat.totient_mul hvq,
    Nat.cast_mul]
  field_simp

/-- Both members of each pair occur with the same factor 1/2. -/
theorem T_eq_residues (a : ℤ) (hv : Squarefree v) :
    T a q v = ∑ r ∈ R v, (wPair r : ℂ) *
      ((progressionT a q r.1 + progressionT a q r.2)/2) := by
  rw [← pairedT_eq a hv, pairedT, ← residueAverage_eq hv, residueAverage, sum_div]
  refine sum_congr rfl fun r _ => ?_
  unfold progressionT
  ring

theorem T_of_coprime {a : ℤ} (ha : a.natAbs.Coprime q)
    (hv : Squarefree v) (hvq : v.Coprime q) :
    T a q v = (moebius q : ℂ) / (q.totient : ℂ) * phase a q (-1) := by
  rw [T_eq_residues a hv]
  simp_rw [progressionT_of_coprime ha hvq, add_self_div_two]
  rw [← sum_mul, ← Complex.ofReal_sum, wPair_sum hv, Complex.ofReal_one, one_mul]

end Intersective.Shifted
