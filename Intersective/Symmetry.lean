import Intersective.SymmetryDefs
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Nat.Factorization.Basic

/-!
## Local roots and symmetry (§§1, 3 and 8)

The CRT gives the converse to the p-adic root characterization.
A simple root gives opposite first-order coefficients for shifts by ±X.
In the cubic case the same factorization as in §8 leaves a rational root of
odd multiplicity, which is p-adically integral for all large p.
-/
noncomputable section
open Polynomial
namespace Intersective

private lemma aeval_hom {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (z : A) (h : ℤ[X]) : aeval (φ z) h = φ (aeval z h) :=
  aeval_algHom_apply φ.toIntAlgHom z h

/-- The converse in the local characterization of intersectivity in §3. -/
theorem intersective_of_padic_roots {h : ℤ[X]}
    (hr : ∀ p : ℕ, ∀ [Fact p.Prime], ∃ z : ℤ_[p], aeval z h = 0) :
    Counting.IsIntersective h := by
  have hz (q : ℕ) (hq : 0 < q) : ∃ x : ZMod q, aeval x h = 0 := by
    induction q using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => exact ⟨0, Subsingleton.elim ..⟩
    | prime_pow p n hp _ =>
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨z, hz⟩ := hr p
      exact ⟨PadicInt.toZModPow n z, by rw [aeval_hom, hz, map_zero]⟩
    | coprime a b ha hb hab ia ib =>
      obtain ⟨x, hx⟩ := ia (by omega)
      obtain ⟨y, hy⟩ := ib (by omega)
      let φ := (ZMod.chineseRemainder hab).symm.toRingHom
      refine ⟨φ (x,y), ?_⟩
      have hh : aeval (x,y) h = (0 : ZMod a × ZMod b) :=
        (aeval_prod_apply (x,y) h).trans (Prod.ext hx hy)
      exact (aeval_hom φ (x,y) h).trans ((congrArg φ hh).trans (map_zero φ))
  intro q hq
  obtain ⟨x,hx⟩ := hz q hq
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
  refine ⟨n, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  simpa using (aeval_algebraMap_apply_eq_algebraMap_eval (A := ZMod q) n h).symm.trans hx

theorem intersective_iff_padic_roots (h : ℤ[X]) :
    Counting.IsIntersective h ↔ ∀ p : ℕ, ∀ [Fact p.Prime], ∃ z : ℤ_[p], aeval z h = 0 :=
  ⟨fun hi => Counting.padic_root hi, intersective_of_padic_roots⟩

/-- The vanishing of the constant term gives a local root. -/
theorem SymmetricAt.exists_root {h : ℤ[X]} {p : ℕ} [Fact p.Prime]
    (hs : SymmetricAt h p) : ∃ z : ℤ_[p], aeval z h = 0 := by
  obtain ⟨z, _, u, _, c, _, _, _, k, _, hk, _, P, _, he, _⟩ := hs
  refine ⟨z, ?_⟩
  have h0 := congrArg (evalRingHom 0) he
  have h1 := (aeval_hom (evalRingHom 0) (C z + C u * X) h).trans h0
  simpa [zero_pow hk.ne'] using h1

theorem StrongSymmetry.isIntersective {h : ℤ[X]} (hs : StrongSymmetry h) :
    Counting.IsIntersective h :=
  intersective_of_padic_roots fun p _ => (hs p).exists_root

/-- A Taylor expansion modulo the square of the increment. -/
private lemma linear_part {A : Type*} [CommRing A] (h : ℤ[X]) (z : A) (Y : A[X]) :
    ∃ R : A[X], aeval (C z + Y) h =
      C (aeval z h) + C (aeval z h.derivative) * Y + Y^2 * R := by
  obtain ⟨R,hR⟩ := exists_mul_sq_add_linear_part_eq_eval_add
    (h.map (algebraMap ℤ A[X])) (C z) Y
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap,
      eval_map_algebraMap] at hR
  rw [← aeval_hom C z h, ← aeval_hom C z h.derivative]
  exact ⟨R, by rw [← hR, mul_comm R, add_comm (_ + _), add_comm (Y^2 * R), ← add_assoc]; rfl⟩

theorem symmetricAt_of_simple_root {p : ℕ} [Fact p.Prime] {h : ℤ[X]} {z : ℤ_[p]}
    (hz : aeval z h = 0) (hd : aeval z h.derivative ≠ 0) : SymmetricAt h p := by
  obtain ⟨R,hR⟩ := linear_part h z X
  obtain ⟨S,hS⟩ := linear_part h z (-X)
  refine ⟨z,z,1,-1,aeval z h.derivative, one_ne_zero, neg_ne_zero.mpr one_ne_zero, hd,
    1,1, Nat.one_pos,Nat.one_pos,R,S, ?_, ?_⟩
  · simpa [hz] using hR
  · simpa [hz, neg_sq] using hS

/-- Simplicity over the complex numbers descends to ℚ and gives a nonzero
derivative at every p-adic integral root. -/
theorem simple_derivative {h : ℤ[X]} (hs : Counting.IsSimple h) {p : ℕ} [Fact p.Prime]
    {z : ℤ_[p]} (hz : aeval z h = 0) : aeval z h.derivative ≠ 0 := by
  have hq : (h.map (Int.castRingHom ℚ)).Separable := by
    apply (separable_map (Rat.castHom ℂ)).mp
    rw [Polynomial.map_map, show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) =
      Int.castRingHom ℂ from Subsingleton.elim ..]
    exact hs
  let φ := algebraMap ℤ_[p] ℚ_[p]
  have he (f : ℤ[X]) : aeval (φ z) (f.map (Int.castRingHom ℚ)) = φ (aeval z f) :=
    (aeval_eq_aeval_map (S := ℚ_[p]) (φ := Int.castRingHom ℚ)
      (Subsingleton.elim ..) f (φ z)).symm.trans (aeval_hom φ z f)
  have h1 := hq.aeval_derivative_ne_zero
    (show aeval (φ z) (h.map (Int.castRingHom ℚ)) = 0 by rw [he, hz, map_zero])
  intro hd
  exact h1 (by rw [derivative_map, he, hd, map_zero])

/-- §8, the first step of Corollary 1.1. -/
theorem squarefree_strong {h : ℤ[X]} (hi : Counting.IsIntersective h)
    (hs : Counting.IsSimple h) : StrongSymmetry h := by
  intro p hp
  obtain ⟨z,hz⟩ := Counting.padic_root hi p
  exact symmetricAt_of_simple_root hz (simple_derivative hs hz)

/-- At a root of the last linear factor of a cubic g²u, the multiplicity
is three if g vanishes there and one otherwise. -/
private theorem symmetricAt_split_cubic {p : ℕ} [Fact p.Prime] {a b c d : ℤ}
    (ha : a ≠ 0) (hc : IsUnit (c : ℤ_[p])) :
    SymmetricAt ((C a * X + C b)^2 * (C c * X + C d)) p := by
  obtain ⟨z,hz⟩ := hc.dvd (a := -(d : ℤ_[p]))
  let G := (a : ℤ_[p]) * z + b
  have hi (v : ℤ) : algebraMap ℤ ℤ_[p][X] v = C (v : ℤ_[p]) := by simp
  have he (Y : ℤ_[p][X]) :
      aeval (C z + Y) ((C a * X + C b)^2 * (C c * X + C d)) =
        (C G + C (a : ℤ_[p])*Y)^2 * (C (c : ℤ_[p])*Y) := by
    simp only [map_mul, map_pow, map_add, aeval_C, aeval_X, hi]
    rw [mul_add (C (c : ℤ_[p])), ← map_mul, ← hz, map_neg]
    simp only [G, map_add, map_mul]
    ring
  by_cases hG : G = 0
  · have hne := mul_ne_zero (pow_ne_zero 2
      (Int.cast_ne_zero.mpr ha : (a : ℤ_[p]) ≠ 0)) hc.ne_zero
    refine ⟨z,z,1,-1,(a : ℤ_[p])^2*c, one_ne_zero, neg_ne_zero.mpr one_ne_zero,
      hne,3,3,by decide,by decide,0,0,?_,?_⟩ <;>
      simp only [he, hG, map_one, map_neg, map_mul, map_zero, map_pow] <;> ring
  · let A := 2 * C G * C (a : ℤ_[p]) * C (c : ℤ_[p])
    let B := C (a : ℤ_[p])^2 * C (c : ℤ_[p]) * X
    refine ⟨z,z,1,-1,G^2*c,one_ne_zero,neg_ne_zero.mpr one_ne_zero,
      mul_ne_zero (pow_ne_zero 2 hG) hc.ne_zero,1,1,by decide,by decide,A+B,A-B,?_,?_⟩ <;>
      simp only [he, A, B, map_one, map_neg, map_mul, map_pow] <;> ring

/-- Arithmetic step of Theorem 4. The van der Corput conclusion uses Theorem 1(ii). -/
theorem cubic_symmetry {h : ℤ[X]} (hd : h.natDegree = 3) (hi : Counting.IsIntersective h) :
    Symmetry h := by
  by_cases hs : Counting.IsSimple h
  · exact (squarefree_strong hi hs).symmetry
  have hn : h ≠ 0 := by intro he; simp [he] at hd
  obtain ⟨g,u,hg,hf⟩ := Counting.repeated_factor hn hs
  have hne : g^2 * u ≠ 0 := hf ▸ hn
  rw [hf, natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    natDegree_pow] at hd
  obtain ⟨a,ha,b,hg'⟩ := natDegree_eq_one.mp (show g.natDegree = 1 by omega)
  obtain ⟨c,hc,d,hu'⟩ := natDegree_eq_one.mp (show u.natDegree = 1 by omega)
  rw [← hg', ← hu'] at hf
  rw [hf]
  refine ⟨c.natAbs, ?_⟩
  intro p hp hlarge
  apply symmetricAt_split_cubic ha
  rw [PadicInt.isUnit_iff]
  apply le_antisymm (PadicInt.norm_le_one _)
  by_contra! hlt
  have hdiv := (PadicInt.norm_int_lt_one_iff_dvd (p := p) c).mp hlt
  have : p ∣ c.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdiv
  exact hlarge.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) this)

end Intersective
