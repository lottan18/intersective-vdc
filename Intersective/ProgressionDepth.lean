import Intersective.ProgressionTaylor
import Intersective.LocalSymmetry

/-! §§7–8. Matching valuations for the two perturbed progressions. -/
noncomputable section
open Polynomial
namespace Intersective
variable {p : ℕ} [Fact p.Prime]

/-- Explicit form of the assertion that a nonzero element has valuation d. -/
def HasDepth (x : ℤ_[p]) (d : ℕ) := ∃ a : ℤ_[p], IsUnit a ∧ x = (p : ℤ_[p])^d * a

namespace HasDepth
variable {x y : ℤ_[p]} {d e : ℕ}

theorem of_ne_zero (hx : x ≠ 0) : HasDepth x x.valuation :=
  ⟨_,(PadicInt.unitCoeff hx).isUnit,(PadicInt.unitCoeff_spec hx).trans (mul_comm ..)⟩

theorem of_unit (hx : IsUnit x) : HasDepth x 0 := ⟨x,hx,by simp⟩

theorem of_pow (d : ℕ) : HasDepth ((p : ℤ_[p])^d) d := ⟨1,isUnit_one,by simp⟩

theorem neg (hx : HasDepth x d) : HasDepth (-x) d := by
  obtain ⟨a,ha,he⟩ := hx
  exact ⟨-a,ha.neg,by rw [he,mul_neg]⟩

theorem mul (hx : HasDepth x d) (hy : HasDepth y e) : HasDepth (x*y) (d+e) := by
  obtain ⟨a,ha,he⟩ := hx
  obtain ⟨b,hb,hf⟩ := hy
  exact ⟨a*b,ha.mul hb,by rw [he,hf,pow_add]; ring⟩

theorem pow (hx : HasDepth x d) (k : ℕ) : HasDepth (x^k) (d*k) := by
  obtain ⟨a,ha,he⟩ := hx
  exact ⟨a^k,ha.pow k,by rw [he,pow_mul,mul_pow]⟩

theorem dvd (hx : HasDepth x d) (hle : e ≤ d) : (p : ℤ_[p])^e ∣ x := by
  obtain ⟨a,_,he⟩ := hx
  exact (pow_dvd_pow (p : ℤ_[p]) hle).trans ⟨a,he⟩

theorem of_small_nat {k : ℕ} (hk : 0 < k) (hp : k < p) : HasDepth (k : ℤ_[p]) 0 := by
  apply of_unit
  rw [← residue_ne_zero_iff_unit, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk hp

end HasDepth

/-- The offset u (p^e t)^j from the chosen root. -/
def pairOffset (u t : ℤ_[p]) (e j : ℕ) := u * ((p : ℤ_[p])^e * t)^j

def progressionPairPhase (h : ℤ[X]) (z u t : ℤ_[p]) (e j b : ℕ) :=
  progression h (z + pairOffset u t e j) (pairOffset u t e j * (p : ℤ_[p])^b)

theorem base_depth {t : ℤ_[p]} (ht : IsUnit t) (e : ℕ) :
    HasDepth ((p : ℤ_[p])^e * t) e := ⟨t,ht,rfl⟩

theorem step_depth {t u : ℤ_[p]} {v : ℕ} (hu : HasDepth u v) (ht : IsUnit t)
    (e j b : ℕ) :
    HasDepth (pairOffset u t e j * (p : ℤ_[p])^b) (e*j + v + b) := by
  rw [Nat.add_comm (e*j) v]
  exact (hu.mul ((base_depth ht e).pow j)).mul (HasDepth.of_pow b)

/-- Taking s ≥ 1 + 2ν_p(k) gives exactly the desired linear depth.
The higher Taylor coefficients are absorbed because e ≥ ν_p(c) + s. -/
theorem pair_phase_linear {h : ℤ[X]} {z u c t : ℤ_[p]} {k j e s v a : ℕ} {P : ℤ_[p][X]}
    (he : aeval (C z + C u * X) h = C c * X^k + X^(k+1) * P)
    (hc : HasDepth c v) (hk : HasDepth (k : ℤ_[p]) a)
    (hj : 1 ≤ j) (hs : 1 + 2*a ≤ s) (he' : v+s ≤ e) (ht : IsUnit t) :
    LinearPhase (progressionPairPhase h z u t e j (s-a))
      (v + e*(k*j) + s) (c * ((p : ℤ_[p])^e * t)^(k*j)) := by
  let y := ((p : ℤ_[p])^e * t)^j
  have hy : HasDepth y (e*j) := (base_depth ht e).pow j
  obtain ⟨U,hU,hc'⟩ := hc.mul (hy.pow k)
  obtain ⟨V,hV,hk'⟩ := hk.mul (HasDepth.of_pow (s-a))
  rw [show a + (s-a) = s by omega] at hk'
  have hdiv : (p : ℤ_[p])^(v+e*j*k+s) ∣ y^(k+1) := by
    apply (hy.pow (k+1)).dvd
    rw [Nat.mul_succ]
    have := Nat.le_mul_of_pos_right e hj
    omega
  rw [Nat.mul_comm k j, ← Nat.mul_assoc, pow_mul]
  exact perturbation_linear he (by omega) (by omega) hU hV hc' hk' hdiv

end Intersective
