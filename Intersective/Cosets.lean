import Intersective.Jet

/-! # Appendix G. The first nonzero digits form a union of cosets

A good reduction hypothesis supplies the lifted root and its local
expansion. For the reverse inclusion an integer chosen modulo p² already
realizes any prescribed nonzero digit in the corresponding coset.
-/

open Polynomial Finset PadicInt
namespace Intersective

variable {h : ℤ[X]} {p : ℕ} [Fact p.Prime]

/-- An integral factor with a nonzero residue fixes both the exponent and
the quotient in a factorization by powers of p. -/
theorem firstDigit_unique {j k : ℕ} {m n : ℤ} (hm : (m : ZMod p) ≠ 0)
    (hn : (n : ZMod p) ≠ 0) (he : (p : ℤ)^j * m = (p : ℤ)^k * n) :
    j = k ∧ m = n := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have le {a b : ℕ} {u v : ℤ} (hu : (u : ZMod p) ≠ 0)
      (h : (p : ℤ)^a * u = (p : ℤ)^b * v) : b ≤ a := by
    by_contra! hab
    rw [← Nat.add_sub_of_le hab.le, pow_add, mul_assoc] at h
    have hu' := mul_left_cancel₀ (pow_ne_zero a hp) h
    apply hu
    rw [hu']
    simp [zero_pow (Nat.sub_pos_of_lt hab).ne']
  obtain rfl := le_antisymm (le hn he.symm) (le hm he)
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero _ hp) he⟩

/-- A nonzero difference in the kernel of reduction is p^s times a unit
with s positive. -/
private theorem split_increment {z x : ℤ_[p]} (hneq : x ≠ z)
    (hx : toZMod x = toZMod z) :
    ∃ (s : ℕ) (u : ℤ_[p]), 1 ≤ s ∧ toZMod u ≠ 0 ∧ x = z + (p : ℤ_[p])^s * u := by
  have hd := sub_ne_zero.mpr hneq
  let u : ℤ_[p] := unitCoeff hd
  let s := (x - z).valuation
  have hu : toZMod u ≠ 0 := ((unitCoeff hd).isUnit.map toZMod).ne_zero
  have he : x - z = (p : ℤ_[p])^s * u := by
    rw [mul_comm]
    exact unitCoeff_spec hd
  refine ⟨s,u,?_,hu,by rw [← he]; ring⟩
  by_contra! hs
  rw [show s = 0 by omega, pow_zero, one_mul] at he
  exact hu (by rw [← he, map_sub, hx, sub_self])

/-- The congruence x ≡ z + p u (mod p²), with x an ordinary integer. -/
theorem realize_increment (z : ℤ_[p]) (u : ZMod p) :
    ∃ (x : ℤ) (v : ℤ_[p]), toZMod v = u ∧ (x : ℤ_[p]) = z + p * v := by
  let y : ℤ_[p] := z + p * (u.val : ℤ_[p])
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective (toZModPow 2 y)
  have hd : (p : ℤ_[p])^2 ∣ (x : ℤ_[p]) - y := by
    rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub,
      map_intCast, hx, sub_self]
  obtain ⟨w, hw⟩ := hd
  refine ⟨x, (u.val : ℤ_[p]) + p * w, ?_, ?_⟩
  · simp
  · unfold y at hw
    linear_combination hw

/-- Evaluate the expansion at an integer x = z + p^s u. The quotient by
p^(rs) is an ordinary integer and has residue c u^r, which is nonzero.
In particular rs is the exact exponent of p in h(x). -/
theorem digit_of_expansion {z u c : ℤ_[p]} {x : ℤ} {r s : ℕ} {P : ℤ_[p][X]}
    (hc : IsUnit c) (he : aeval (C z + X) h = X^r * (C c + X * P))
    (hs : 1 ≤ s) (hu : toZMod u ≠ 0) (hx : (x : ℤ_[p]) = z + (p : ℤ_[p])^s * u) :
    ∃ m : ℤ, h.eval x = (p : ℤ)^(r*s) * m ∧
      (m : ZMod p) = toZMod c * (toZMod u)^r ∧ (m : ZMod p) ≠ 0 := by
  let d := (p : ℤ_[p])^s * u
  let w := (c + d * P.eval d) * u^r
  have hw : ((h.eval x : ℤ) : ℤ_[p]) = (p : ℤ_[p])^(r*s) * w := by
    have hcomp : aeval ((evalRingHom d) (C z + X)) h = (evalRingHom d) (aeval (C z + X) h) :=
      aeval_algHom_apply (evalRingHom d).toIntAlgHom (C z + X) h
    rw [he] at hcomp
    have hxe : (evalRingHom d) (C z + X) = (x : ℤ_[p]) := by
      simp [d, hx]
    rw [hxe] at hcomp
    have hcast : aeval (x : ℤ_[p]) h = ((h.eval x : ℤ) : ℤ_[p]) := by
      simp [aeval_def, eval₂_eq_eval_map]
    rw [← hcast, hcomp]
    simp only [coe_evalRingHom, eval_mul, eval_pow, eval_X, eval_C, eval_add, w]
    rw [Nat.mul_comm r s, pow_mul]
    unfold d
    ring
  obtain ⟨m, hm⟩ := (pow_p_dvd_int_iff (p := p) (r*s) (h.eval x)).mp ⟨w,hw⟩
  have hmc : (m : ℤ_[p]) = w := by
    rw [hm, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hw
    exact mul_left_cancel₀ (pow_ne_zero _ (NeZero.ne (p : ℤ_[p]))) hw
  have hres : (m : ZMod p) = toZMod c * (toZMod u)^r := by
    rw [← map_intCast toZMod, hmc]
    simp [w, d, zero_pow (show s ≠ 0 by omega)]
  exact ⟨m,hm,hres,hres.symm ▸ mul_ne_zero (hc.map toZMod).ne_zero (pow_ne_zero _ hu)⟩

/-- The lift of a residue root of given order has the same order, and its
leading Taylor coefficient reduces to the prescribed jet. -/
theorem lift_root_of_order (hg : GoodReduction h p) {v : ZMod p} {r : ℕ} (hr : 1 ≤ r)
    (hv : rootOfOrder h r v) :
    ∃ (z c : ℤ_[p]) (P : ℤ_[p][X]), toZMod z = v ∧ IsUnit c ∧ toZMod c = jet h r v ∧
      aeval (C z + X) h = X^r * (C c + X * P) := by
  obtain ⟨z,hz,_,k,c,P,_,_,hc,he⟩ := hg.lift v (hv.isRoot hr)
  obtain ⟨hk,hjet⟩ := jet_of_expansion hc he
  rw [hz] at hk hjet
  obtain rfl := hv.unique hk
  exact ⟨z,c,P,hz,hc,hjet.symm,he⟩

/-- Every nonzero first digit comes from a lifted root and a unit. -/
theorem firstDigit_in_coset (hg : GoodReduction h p) {v : ZMod p}
    (hv : v ∈ firstDigits h p) :
    ∃ r ∈ Icc 1 h.natDegree, ∃ z u : ZMod p,
      rootOfOrder h r z ∧ u ≠ 0 ∧ v = jet h r z * u^r := by
  obtain ⟨hv0,x,j,m,hj,hm,rfl⟩ := hv
  have hx : aeval (x : ZMod p) h = 0 := by
    have hc : aeval (x : ZMod p) h = ((h.eval x : ℤ) : ZMod p) := by
      simp [aeval_def, eval₂_eq_eval_map]
    rw [hc, hm]
    simp [zero_pow (show j ≠ 0 by omega)]
  obtain ⟨z,hz,hroot,r,c,P,hr,hr',hc,he⟩ := hg.lift _ hx
  have hneq : (x : ℤ_[p]) ≠ z := by
    intro hxz
    have hx0 : aeval (x : ℤ_[p]) h = 0 := by rw [hxz,hroot]
    have hc' : aeval (x : ℤ_[p]) h = ((h.eval x : ℤ) : ℤ_[p]) := by
      simp [aeval_def, eval₂_eq_eval_map]
    rw [hc', hm, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hx0
    have hm0 : (m : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr
      (fun h => hv0 (by rw [h,Int.cast_zero]))
    exact mul_ne_zero (pow_ne_zero j (NeZero.ne (p : ℤ_[p]))) hm0 hx0
  obtain ⟨s,u,hs,hu,hxu⟩ := split_increment hneq (by rw [map_intCast,hz])
  obtain ⟨n,hn,hres,hn0⟩ := digit_of_expansion hc he hs hu hxu
  have heq := (firstDigit_unique hv0 hn0 (hm.symm.trans hn)).2
  obtain ⟨hord,hjet⟩ := jet_of_expansion hc he
  exact ⟨r,mem_Icc.mpr ⟨hr,hr'⟩,toZMod z,toZMod u,hord,hu,by rw [heq,hjet,hres]⟩

/-- The choice x ≡ z + p u modulo p² realizes the indicated coset
element already with s = 1. -/
theorem coset_in_firstDigits (hg : GoodReduction h p) {v u : ZMod p} {r : ℕ}
    (hr : 1 ≤ r) (hv : rootOfOrder h r v) (hu : u ≠ 0) :
    jet h r v * u^r ∈ firstDigits h p := by
  obtain ⟨z,c,P,_,hc,hjet,he⟩ := lift_root_of_order hg hr hv
  obtain ⟨x,w,hw,hx⟩ := realize_increment z u
  obtain ⟨m,hm,hres,_⟩ := digit_of_expansion (x := x) (u := w) (s := 1) hc he
    le_rfl (hw.symm ▸ hu) (by rw [pow_one,hx])
  rw [mul_one] at hm
  exact ⟨mul_ne_zero hv.2 (pow_ne_zero r hu),x,r,m,hr,hm,by rw [hres,hw,hjet]⟩

/-- The equality of first nonzero digits with the union of jet cosets
at a prime of good reduction. -/
theorem coset_description (hg : GoodReduction h p) : CosetDescription h p := by
  intro v
  refine ⟨firstDigit_in_coset hg, ?_⟩
  rintro ⟨r,hr,z,u,hz,hu,rfl⟩
  exact coset_in_firstDigits hg (mem_Icc.mp hr).1 hz hu

end Intersective
