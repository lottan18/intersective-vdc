import Intersective.IntegerFejer
import Intersective.IntegerClassification

/-! # The nonconstant polynomial of degree one

For h(X) = aX+b, intersectivity implies a ∣ b. The positive inputs
already give all positive multiples of a suitable integer, up to sign.
Use the Fejér witness on these multiples.
-/
noncomputable section
open Polynomial Filter Real
namespace Intersective

theorem linear_progression {h : ℤ[X]} (hk : h.natDegree = 1)
    (hi : Counting.IsIntersective h) :
    ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ, 0 < m →
      ((d*m:ℕ):ℤ) ∈ values h ∨ -((d*m:ℕ):ℤ) ∈ values h := by
  obtain ⟨a,ha,b,rfl⟩ := natDegree_eq_one.mp hk
  have hd : a ∣ b := by
    obtain ⟨n,hn⟩ := hi a.natAbs (Int.natAbs_pos.mpr ha)
    rw [Int.natCast_natAbs,abs_dvd,eval_add,eval_mul,eval_C,eval_X,eval_C] at hn
    exact (dvd_add_right (dvd_mul_right _ _)).mp hn
  obtain ⟨t,rfl⟩ := hd
  let L := t.natAbs + 1
  let d := a.natAbs * L
  have hL : 0 < L := Nat.succ_pos _
  have hd' : 0 < d := Nat.mul_pos (Int.natAbs_pos.mpr ha) hL
  refine ⟨d,hd',fun m hm => ?_⟩
  let x := ((L*m:ℕ):ℤ) - t
  have hx : 0 < x := by
    have hu := Nat.le_mul_of_pos_right L hm
    unfold x
    unfold L at hu ⊢
    omega
  have hev : (C a * X + C (a*t)).eval (x.toNat:ℤ) = a * (L:ℤ) * m := by
    rw [Int.toNat_of_nonneg hx.le,eval_add,eval_mul,eval_C,eval_X,eval_C]
    unfold x
    rw [Nat.cast_mul]
    ring
  have habs : (a * (L:ℤ) * m).natAbs = d*m := by simp [d,Int.natAbs_mul]
  have hpos : ((d*m:ℕ):ℤ) ≠ 0 := by positivity
  rcases Int.natAbs_eq_iff.mp habs with hplus | hminus
  · exact Or.inl ⟨hpos,x.toNat,by omega,hev.trans hplus⟩
  · exact Or.inr ⟨neg_ne_zero.mpr hpos,x.toNat,by omega,hev.trans hminus⟩

theorem linear_upper {h : ℤ[X]} (hk : h.natDegree = 1) (hi : Counting.IsIntersective h) :
    PowerBound h 1 := by
  obtain ⟨d,hd,hF⟩ := linear_progression hk hi
  refine ⟨d,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine (Fejer.progression_bound hd hF).trans ?_
  rw [rpow_neg_one,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.lt_mul_div_succ N hd).le

theorem linear_strong_symmetry {h : ℤ[X]} (hk : h.natDegree = 1)
    (hi : Counting.IsIntersective h) : SeriesStrongSymmetry h := by
  obtain ⟨a,ha,b,rfl⟩ := natDegree_eq_one.mp hk
  intro p hp
  obtain ⟨z,hz⟩ := Counting.padic_root hi p
  apply seriesSymmetricAt_of_simple_root hz
  simpa [derivative_mul] using (Int.cast_ne_zero.mpr ha : (a : ℤ_[p]) ≠ 0)

end Intersective
