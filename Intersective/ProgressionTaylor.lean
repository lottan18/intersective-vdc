import Intersective.Progression
import Mathlib.Algebra.Polynomial.Taylor

/-! §7, Cases 2 and 3. Perturbing an expansion with a prescribed
first nonzero coefficient. These identities hold before reduction. -/
noncomputable section
open Polynomial
namespace Intersective
variable {p : ℕ} [Fact p.Prime]

/-- Binomial expansion retaining the linear term. -/
lemma binomial_remainder (k b : ℕ) :
    ∃ R : ℤ_[p][X], (1 + C ((p : ℤ_[p])^b) * X)^k =
      1 + C ((k : ℤ_[p]) * p^b) * X + C ((p : ℤ_[p])^(2*b)) * R := by
  obtain ⟨A,hA⟩ := exists_mul_sq_add_linear_part_eq_eval_add
    (X^k : ℤ_[p][X][X]) 1 (C ((p : ℤ_[p])^b) * X)
  rw [derivative_X_pow] at hA
  simp only [eval_mul,eval_pow,eval_X,eval_C,one_pow,mul_one] at hA
  refine ⟨X^2 * A, ?_⟩
  rw [← hA, Nat.mul_comm 2 b, pow_mul]
  simp only [map_pow,map_mul,map_natCast]
  ring

/-- A polynomial evaluated at 1+p^b X has constant reduction for b ≥ 1. -/
lemma near_one_remainder (P : ℤ_[p][X]) {b : ℕ} (hb : 1 ≤ b) :
    ∃ R : ℤ_[p][X], P.comp (1 + C ((p : ℤ_[p])^b) * X) =
      C (P.eval 1) + C (p : ℤ_[p]) * R := by
  let t := 1 + C ((p : ℤ_[p])^b) * X
  have hd : t - 1 ∣ P.comp t - P.comp 1 := by
    simpa only [comp,eval₂_eq_eval_map] using sub_dvd_eval_sub t 1 (P.map C)
  obtain ⟨R,hR⟩ := hd
  obtain ⟨w,hw⟩ := pow_dvd_pow (p : ℤ_[p]) hb
  rw [pow_one] at hw
  refine ⟨C w * X * R, ?_⟩
  rw [comp_one,sub_eq_iff_eq_add] at hR
  unfold t at hR
  rw [hR, add_sub_cancel_left, hw, map_mul]
  ring

/-- Substitute yT in the given expansion at z. The factor y^(k+1)
can be taken out of all higher terms. -/
lemma expanded_progression {K : Type*} [CommRing K] {h : ℤ[X]} {z u c : K} {k : ℕ} {P : K[X]}
    (he : aeval (C z + C u * X) h = C c * X^k + X^(k+1) * P)
    (y t : K) :
    ∃ A : K[X], let T := 1 + C t * X
      aeval (C (z+u*y) + C (u*y*t) * X) h =
        C (c*y^k) * T^k + C (y^(k+1)) * A.comp T := by
  let T := 1 + C t * X
  let φ := compRingHom (C y * T)
  have hφ (v : K) : φ (C v) = C v := C_comp
  have hX : φ X = C y * T := X_comp
  have hh : aeval (φ (C z + C u * X)) h = φ (aeval (C z + C u * X) h) :=
    aeval_algHom_apply φ.toIntAlgHom _ _
  have harg : φ (C z + C u * X) = C (z+u*y) + C (u*y*t) * X := by
    rw [map_add φ, map_mul φ, hφ z, hφ u, hX]
    simp only [map_add,map_mul]
    unfold T
    ring
  rw [harg,he] at hh
  simp only [map_add φ,map_mul φ,map_pow φ,hφ c,hX] at hh
  refine ⟨X^(k+1) * P.comp (C y * X), ?_⟩
  dsimp only
  have ht : (X^(k+1) * P.comp (C y * X)).comp T = T^(k+1) * φ P := by
    rw [mul_comp,pow_comp,X_comp,comp_assoc,mul_comp,C_comp,X_comp]
    rfl
  refine hh.trans ?_
  rw [ht]
  simp only [map_mul C,map_pow C,mul_pow,mul_assoc]
  rfl

/-- The leading coefficient has valuation D. The perturbation exponent
b is chosen so that k p^b has valuation s but 2b ≥ s+1. -/
theorem perturbation_linear {h : ℤ[X]} {z u c y U V : ℤ_[p]} {k b D s : ℕ}
    {P : ℤ_[p][X]} (he : aeval (C z + C u * X) h = C c * X^k + X^(k+1) * P)
    (hb : 1 ≤ b) (hbs : s+1 ≤ 2*b)
    (hU : IsUnit U) (hV : IsUnit V)
    (hc : c * y^k = (p : ℤ_[p])^D * U)
    (hk : (k : ℤ_[p]) * p^b = (p : ℤ_[p])^s * V)
    (hy : (p : ℤ_[p])^(D+s) ∣ y^(k+1)) :
    LinearPhase (progression h (z+u*y) (u*y*p^b)) (D+s) (c*y^k) := by
  obtain ⟨A,hA⟩ := expanded_progression he y ((p : ℤ_[p])^b)
  obtain ⟨R,hR⟩ := binomial_remainder (p := p) k b
  obtain ⟨S,hS⟩ := near_one_remainder A hb
  obtain ⟨w,hw⟩ := pow_dvd_pow (p : ℤ_[p]) hbs
  obtain ⟨v,hv⟩ := hy
  refine ⟨v*A.eval 1,U*V,C (U*w)*R+C v*S,hU.mul hV,?_⟩
  unfold progression
  dsimp only at hA
  rw [hA,hR,hS,hv,hw,hc,hk,pow_succ,pow_add]
  simp only [map_mul]
  ring

end Intersective
