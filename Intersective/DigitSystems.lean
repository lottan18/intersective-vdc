import Intersective.GeneralLower

/-! Appendix F. Reduction from the root-coset description of the first
nonzero digits to a finite list of polynomial systems. -/
open Polynomial Finset
noncomputable section
namespace Intersective

def jet (h : ℤ[X]) {p : ℕ} (r : ℕ) (z : ZMod p) : ZMod p := aeval z (hasseDeriv r h)

def rootOfOrder (h : ℤ[X]) {p : ℕ} (r : ℕ) (z : ZMod p) :=
  (∀ i < r, jet h i z = 0) ∧ jet h r z ≠ 0

/-- The equality of the digits with the union of multiplicative cosets. -/
def CosetDescription (h : ℤ[X]) (p : ℕ) :=
  ∀ x : ZMod p, x ∈ firstDigits h p ↔ ∃ r ∈ Icc 1 h.natDegree, ∃ z u : ZMod p,
    rootOfOrder h r z ∧ u ≠ 0 ∧ x = jet h r z * u^r

def Soluble (h : ℤ[X]) (p : ℕ) :=
  ∃ r ∈ Icc 1 h.natDegree, ∃ s ∈ Icc 1 h.natDegree, ∃ z z' t w : ZMod p,
    (∀ i < r, jet h i z = 0) ∧ (∀ i < s, jet h i z' = 0) ∧
    jet h r z + jet h s z' * t ^ (Nat.gcd r s) = 0 ∧
    w * t * jet h r z * jet h s z' = 1

section Local
variable {p : ℕ} [Fact p.Prime] {h : ℤ[X]}

theorem coset_stable (hd : CosetDescription h p)
    (b : ZMod p) (hb : b ≠ 0) (x : ZMod p) :
    b ^ digitExponent h.natDegree * x ∈ firstDigits h p ↔ x ∈ firstDigits h p := by
  have closed (v : ZMod p) (hv : v ≠ 0) (u : ZMod p) (hu : u ∈ firstDigits h p) :
      v ^ digitExponent h.natDegree * u ∈ firstDigits h p := by
    obtain ⟨r,hr,z,t,hz,ht,rfl⟩ := (hd u).mp hu
    obtain ⟨m,hm⟩ := (show r ∣ digitExponent h.natDegree from dvd_lcm (f := id) hr)
    refine (hd _).mpr ⟨r,hr,z,v^m*t,hz,mul_ne_zero (pow_ne_zero m hv) ht,?_⟩
    rw [hm, Nat.mul_comm r m, pow_mul, mul_pow]
    ring
  refine ⟨fun hu => ?_, closed b hb x⟩
  have he := closed _ (inv_ne_zero hb) _ hu
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hb, one_pow, one_mul] at he

/-- Bézout's identity gives the needed quotient description in the unit group. -/
theorem powers_quotient {r s : ℕ} {t : ZMod p} (ht : t ≠ 0) :
    ∃ u v : ZMod p, u ≠ 0 ∧ v ≠ 0 ∧ t ^ Nat.gcd r s * u^r = v^s := by
  let a := Units.mk0 t ht
  have he : a^(Nat.gcd r s) * (a^(-Nat.gcdA r s))^r = (a^(Nat.gcdB r s))^s := by
    rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, mul_comm (r:ℤ), mul_comm (s:ℤ),
      zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_neg, inv_pow]
    simp [mul_assoc]
  refine ⟨↑(a^(-Nat.gcdA r s)),↑(a^(Nat.gcdB r s)),Units.ne_zero _,Units.ne_zero _,?_⟩
  simpa [Units.val_pow_eq_pow_val, a] using congrArg Units.val he

theorem soluble_iff_opposites (hd : CosetDescription h p) :
    Soluble h p ↔ ∃ x ∈ firstDigits h p, -x ∈ firstDigits h p := by
  constructor
  · rintro ⟨r,hr,s,hs,z,z',t,w,hz,hz',he,hw⟩
    have hn : w * t * jet h r z * jet h s z' ≠ 0 := by rw [hw]; exact one_ne_zero
    obtain ⟨hn,hb⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨hn,ha⟩ := mul_ne_zero_iff.mp hn
    obtain ⟨u,v,hu,hv,ht⟩ := powers_quotient (r := r) (s := s) (right_ne_zero_of_mul hn)
    refine ⟨_,(hd _).mpr ⟨r,hr,z,u,⟨hz,ha⟩,hu,rfl⟩,
      (hd _).mpr ⟨s,hs,z',v,⟨hz',hb⟩,hv,?_⟩⟩
    rw [← ht, ← mul_assoc, eq_neg_of_add_eq_zero_left he]
    ring
  · rintro ⟨x,hx,hneg⟩
    obtain ⟨r,hr,z,u,⟨hz,ha⟩,hu,he⟩ := (hd _).mp hx
    obtain ⟨s,hs,z',v,⟨hz',hb⟩,hv,he'⟩ := (hd _).mp hneg
    let d := Nat.gcd r s
    let t := v^(s/d) / u^(r/d)
    have ht : t ≠ 0 := div_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hu)
    refine ⟨r,hr,s,hs,z,z',t,(t * jet h r z * jet h s z')⁻¹,hz,hz',?_,?_⟩
    · have ht' : t ^ d = v^s / u^r := by
        unfold t
        rw [div_pow, ← pow_mul, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_right r s),
          Nat.div_mul_cancel (Nat.gcd_dvd_left r s)]
      rw [ht', ← mul_div_assoc, ← he', neg_div, he, mul_div_cancel_right₀ _ (pow_ne_zero _ hu)]
      exact add_neg_cancel _
    · field_simp

end Local

theorem infinite_bad_primes {h : ℤ[X]} (hs : ¬Symmetry h) :
    {p | IsBad h p}.Infinite := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro N
  by_contra! he
  apply hs
  refine ⟨N, fun p hp hN => ?_⟩
  by_contra hbad
  exact hN.not_ge (he p ⟨hp,hbad⟩)

end Intersective
