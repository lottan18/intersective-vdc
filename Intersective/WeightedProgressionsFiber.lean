import Intersective.WeightedProgressionsCRT

/-!
# Lemma 5.4. Multiplicity of the values on one progression

For d = gcd(ℓ,q), the map x ↦ r + ℓx modulo q visits every value
congruent to r modulo d exactly d times. We count by translation.
-/
noncomputable section
open Finset
namespace Intersective.WeightedProgressions
variable {q : ℕ} [NeZero q]

/-- Bézout's identity shows that any two points of the same residue
class modulo d differ by a multiple of ℓ in ℤ/qℤ. -/
private theorem difference (ℓ : ℕ) (y r : ZMod q)
    (h : ZMod.castHom (Nat.gcd_dvd_right ℓ q) (ZMod (ℓ.gcd q)) y =
      ZMod.castHom (Nat.gcd_dvd_right ℓ q) (ZMod (ℓ.gcd q)) r) :
    ∃ z : ZMod q, y = r + ℓ*z := by
  let φ := ZMod.castHom (Nat.gcd_dvd_right ℓ q) (ZMod (ℓ.gcd q))
  have he : (↑(y-r).val : ZMod (ℓ.gcd q)) = 0 := by
    rw [← map_natCast φ,ZMod.natCast_zmod_val,map_sub,sub_eq_zero]
    exact h
  obtain ⟨t,ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp he
  have hb : ((ℓ.gcd q:ℕ) : ZMod q) = (ℓ:ZMod q) * ℓ.gcdA q := by
    have hh := congrArg (fun z : ℤ => (z : ZMod q)) (Nat.gcd_eq_gcd_ab ℓ q)
    simpa using hh
  refine ⟨ℓ.gcdA q * (t:ZMod q), ?_⟩
  rw [← mul_assoc,← hb,← Nat.cast_mul,← ht,ZMod.natCast_zmod_val,add_sub_cancel]

/-- Each fiber of reduction modulo d has size q/d. Writing this without
division lets the case d = q be handled in the same way. -/
private theorem reduction_sum {d : ℕ} [NeZero d] (hd : d ∣ q) (H : ZMod d → ℂ) :
    (d:ℂ) * (∑ y : ZMod q, H (ZMod.castHom hd (ZMod d) y)) = (q:ℂ) * ∑ z, H z := by
  let φ := ZMod.castHom hd (ZMod d)
  have hleft (z : ZMod d) : ∑ y, H (φ y+z) = ∑ y, H (φ y) := by
    obtain ⟨t,ht⟩ := ZMod.castHom_surjective hd z
    change φ t = z at ht
    subst z
    simp_rw [← map_add]
    exact Equiv.sum_comp (Equiv.addRight t) (fun y => H (φ y))
  have hright (y : ZMod q) : ∑ z, H (φ y+z) = ∑ z, H z :=
    Equiv.sum_comp (Equiv.addLeft _) H
  have he := sum_comm (s:=univ) (t:=univ) (f:=fun z y => H (φ y+z))
  simpa only [hleft,hright,sum_const,card_univ,ZMod.card,nsmul_eq_mul] using he

theorem affine_sum (f : ZMod q → ℂ) (r ℓ : ℕ) :
    ∑ x : ZMod q, f (r+ℓ*x) =
      (ℓ.gcd q:ℂ) * ∑ y : ZMod q with y.val ≡ r [MOD ℓ.gcd q], f y := by
  let d := ℓ.gcd q
  let : NeZero d := ⟨Nat.gcd_ne_zero_right (NeZero.ne q)⟩
  let φ := ZMod.castHom (Nat.gcd_dvd_right ℓ q) (ZMod d)
  let R : ZMod q := r
  let F (y : ZMod q) := ∑ x : ZMod q, f (y + ℓ*x)
  let H (z : ZMod d) := if z = φ R then F R else 0
  let g (y : ZMod q) := if φ y = φ R then f y else 0
  have he (y : ZMod q) : H (φ y) = ∑ x : ZMod q, g (y + ℓ*x) := by
    have hℓ : φ ℓ = 0 := by
      rw [map_natCast,ZMod.natCast_eq_zero_iff]
      exact Nat.gcd_dvd_left _ _
    simp only [H,g,map_add φ,map_mul φ,hℓ,zero_mul,add_zero]
    by_cases hy : φ y = φ R
    · simp only [hy,ite_true]
      obtain ⟨z,hz⟩ := difference ℓ y R hy
      rw [hz]
      unfold F
      symm
      refine Fintype.sum_equiv (Equiv.addLeft z) _ _ fun x => ?_
      change f (R + ℓ*z + ℓ*x) = f (R + ℓ*(z+x))
      rw [mul_add,add_assoc]
    · simp [hy]
  have ht : (∑ z, H z) = F R := by simp [H]
  have hg (x : ZMod q) : ∑ y, g (y + ℓ*x) = ∑ y, g y :=
    Equiv.sum_comp (Equiv.addRight _) g
  have hw : ∑ y, g y = ∑ y : ZMod q with y.val ≡ r [MOD ℓ.gcd q], f y := by
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    have hc : φ y = φ R ↔ y.val ≡ r [MOD ℓ.gcd q] := by
      have hy : φ y = (y.val:ZMod d) := by rw [← map_natCast φ,ZMod.natCast_zmod_val]
      rw [hy,show φ R = (r:ZMod d) from map_natCast φ _, ZMod.natCast_eq_natCast_iff]
    simp only [g,hc]
  have h := reduction_sum (Nat.gcd_dvd_right ℓ q) H
  change (d:ℂ) * (∑ y, H (φ y)) = (q:ℂ) * ∑ z, H z at h
  rw [ht] at h
  simp_rw [he] at h
  rw [sum_comm] at h
  simp only [hg,hw,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
  rw [mul_left_comm (d:ℂ)] at h
  exact mul_left_cancel₀ (NeZero.ne (q:ℂ)) h.symm

theorem fiber_card (r ℓ : ℕ) (y : ZMod q) :
    (univ.filter fun x : ZMod q => r + ℓ*x = y).card =
      if y.val ≡ r [MOD ℓ.gcd q] then ℓ.gcd q else 0 := by
  have h := affine_sum (fun z : ZMod q => if z = y then 1 else 0) r ℓ
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  by_cases he : y.val ≡ r [MOD ℓ.gcd q]
  · rw [ite_eq_left he]
    exact_mod_cast (show (((univ.filter fun x : ZMod q => r + ℓ*x = y).card : ℕ):ℂ) =
      (ℓ.gcd q:ℂ) by simpa [he] using h)
  · rw [ite_eq_right he]
    exact_mod_cast (show (((univ.filter fun x : ZMod q => r + ℓ*x = y).card : ℕ):ℂ) =
      0 by simpa [he] using h)

end Intersective.WeightedProgressions
