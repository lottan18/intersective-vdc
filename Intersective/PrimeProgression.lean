import Intersective.PrimePairs
import Intersective.PrimeCRTVariance

/-! # The normalization of the complete sum

The variable x runs once through the fiber above r in the reduction
from vq to v. The resulting average over units modulo vq descends to
the lcm used for the character calculation.
-/

noncomputable section
open Finset
namespace Intersective.Shifted

variable {v q : ℕ} [NeZero v] [NeZero q]

private theorem fiber_sum (r : ZMod v) (hr : IsUnit r) (f : ZMod q → ℂ) :
    (∑ x : ZMod q with (r.val + v*x.val).Coprime q, f ((r.val + v*x.val : ℕ) : ZMod q)) =
      ∑ y : ZMod (v*q) with IsUnit y ∧ (ZMod.cast y : ZMod v) = r, f (ZMod.cast y) := by
  let y (x : ZMod q) : ℕ := r.val + v*x.val
  have red (x : ZMod q) : (y x : ZMod v) = r := by simp [y]
  have ht (x : ZMod q) : y x < v*q := by
    have e := Nat.mul_le_mul_left v (show x.val+1 ≤ q from ZMod.val_lt x)
    rw [Nat.mul_add,Nat.mul_one] at e
    unfold y
    have := ZMod.val_lt r
    omega
  refine sum_bij (fun x _ => (y x : ZMod (v*q))) ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right,
      ZMod.cast_natCast (dvd_mul_right v q)]
    exact ⟨⟨(ZMod.isUnit_iff_coprime _ _).mp (by rwa [red]),(mem_filter.mp hx).2⟩,red x⟩
  · intro x _ z _ hx
    have he := congrArg ZMod.val hx
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (ht x), Nat.mod_eq_of_lt (ht z)] at he
    exact ZMod.val_injective q (Nat.eq_of_mul_eq_mul_left (NeZero.pos v) (Nat.add_left_cancel he))
  · intro u hu
    obtain ⟨hu,hr'⟩ := (mem_filter.mp hu).2
    have he : u.val % v = r.val := by
      rw [← ZMod.val_natCast, ZMod.natCast_val,hr']
    have huq : u.val / v < q := by
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos v),mul_comm q v]; exact ZMod.val_lt _
    let x : ZMod q := (u.val / v : ℕ)
    have e : y x = u.val := by
      unfold y x
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt huq, ← he, Nat.mod_add_div]
    have hc : u.val.Coprime (v*q) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by rwa [ZMod.natCast_zmod_val])
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, show (y x).Coprime q from
      e.symm ▸ (Nat.coprime_mul_iff_right.mp hc).2⟩, by rw [e,ZMod.natCast_zmod_val]⟩
  · intro x _
    rw [ZMod.cast_natCast (dvd_mul_left q v)]

def pairedT (a : ℤ) (q v : ℕ) [NeZero q] [NeZero v] : ℂ :=
  pairAverage v (fun r => ∑ x : ZMod q with (r.val + v*x.val).Coprime q,
    phase a q (((r.val + v*x.val : ℕ) : ZMod q) - 1)) / (↑(v*q).totient : ℂ)

theorem pairedT_eq (a : ℤ) (hv : Squarefree v) : pairedT a q v = T a q v := by
  let f (y : ZMod (v*q)) := phase a q ((ZMod.cast y : ZMod q)-1)
  let A (r : ZMod v) := ∑ y : ZMod (v*q) with IsUnit y,
    if (ZMod.cast y : ZMod v) = r then f y else 0
  trans pairAverage v A / (↑(v*q).totient : ℂ)
  · rw [pairedT, pairAverage_first, pairAverage_first]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : pairWeight v t = 0
    · simp [ht]
    · have hr := (pairWeight_admissible hv t ht).1
      unfold A f
      rw [← sum_filter,filter_filter]
      exact congrArg (_ * ·) (fiber_sum (1+t) hr (fun y => phase a q (y-1)))
  let M := v.lcm q
  let : NeZero M := ⟨(Nat.lcm_pos (NeZero.pos v) (NeZero.pos q)).ne'⟩
  let F (z : ZMod M) :=
    (∏ s ∈ v.primeFactors, (Umod s (ZMod.cast z) : ℂ)) * phase a q (ZMod.cast z)
  change _ = unitMean M (fun y => F (y-1))
  rw [← unitMean_map_shift (Nat.lcm_dvd_mul v q) F, unitMean_eq_sum,
    sum_units (fun y : ZMod (v*q) => F (ZMod.cast (y-1)))]
  congr 1
  unfold A
  rw [pairAverage_sum _ (fun (y : ZMod (v*q)) (r : ZMod v) =>
    if (ZMod.cast y : ZMod v) = r then f y else 0)]
  refine sum_congr rfl fun y _ => ?_
  rw [pair_pick hv]
  unfold F f
  rw [cast_cast (Nat.dvd_lcm_right v q) (Nat.lcm_dvd_mul v q),
    ZMod.cast_sub (R := ZMod q) (dvd_mul_left q v), ZMod.cast_one (R := ZMod q) (dvd_mul_left q v)]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  rw [← ZMod.cast_one (R := ZMod v) (dvd_mul_right v q), ← ZMod.cast_sub (R := ZMod v) (dvd_mul_right v q),
    cast_cast hd (dvd_mul_right v q),cast_cast (hd.trans (Nat.dvd_lcm_left v q)) (Nat.lcm_dvd_mul v q)]

end Intersective.Shifted
