import Intersective.LocalSymmetry
import Mathlib.RingTheory.PowerSeries.Order

/-!
# The power series condition (1.2) and the leading terms in Lemma 6.1

Write each path as z + t^m U(t), with U(0) nonzero.  The first nonzero
coefficient of the composite at this root of multiplicity k is hₖ(z)U(0)^k
in degree mk.  This gives the expansions used throughout the local estimates,
including at small primes where the coefficients need not be units.
-/

noncomputable section
open Polynomial
namespace Intersective

/-- The two paths in (1.2), also used over the residue field in Appendix D. -/
def OppositeSeries {R : Type*} [CommRing R] (h : ℤ[X]) (f g : PowerSeries R) : Prop :=
  aeval (PowerSeries.constantCoeff f) h = 0 ∧ aeval (PowerSeries.constantCoeff g) h = 0 ∧
  aeval f h = -aeval g h ∧ aeval f h ≠ 0

/-- Condition (1.2) at a single prime. -/
def SeriesSymmetricAt (h : ℤ[X]) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ f g : PowerSeries ℤ_[p], OppositeSeries h f g

def SeriesSymmetry (h : ℤ[X]) : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], N < p → SeriesSymmetricAt h p

def SeriesStrongSymmetry (h : ℤ[X]) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], SeriesSymmetricAt h p

namespace SeriesExpansion
variable {R : Type*} [CommRing R] {h : ℤ[X]}

lemma aeval_hom {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (z : A) (h : ℤ[X]) : aeval (φ z) h = φ (aeval z h) :=
  by
    let ψ : A →ₐ[ℤ] B := { φ with
      commutes' := fun x => DFunLike.congr_fun
        (Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)) x }
    exact aeval_algHom_apply ψ z h

/-- Substitution into the translated polynomial h(z + X). -/
lemma translate (z : R) (Y : PowerSeries R) (h : ℤ[X]) :
    aeval (PowerSeries.C z + Y) h = aeval Y (aeval (C z + X) h) := by
  have he := aeval_hom (aeval Y (R := R)).toRingHom (C z + X) h
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, aeval_C, aeval_X] at he
  exact he

/-- Factoring off the first power of X in a polynomial vanishing at zero. -/
lemma splitPoly {P : R[X]} (hp : P ≠ 0) (hz : P.eval 0 = 0) :
    ∃ (k : ℕ) (a : R) (Q : R[X]), 0 < k ∧ a ≠ 0 ∧ P = X^k * (C a + X * Q) := by
  obtain ⟨Q,hQ,hn⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero, X_dvd_iff, coeff_zero_eq_eval_zero] at hQ hn
  have hk : 0 < P.rootMultiplicity 0 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero, one_mul] at hQ
    exact hn (hQ ▸ hz)
  have hd : X ∣ Q - C (Q.eval 0) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_C, sub_self]
  obtain ⟨L,hL⟩ := hd
  refine ⟨_, _, L, hk, hn, ?_⟩
  rw [← hL, add_sub_cancel]
  exact hQ

/-- Remove the constant term of the path and factor the remaining series. -/
lemma splitPath {f : PowerSeries R} (hz : aeval (PowerSeries.constantCoeff f) h = 0)
    (hn : aeval f h ≠ 0) :
    ∃ (m : ℕ) (U : PowerSeries R), 0 < m ∧ PowerSeries.constantCoeff U ≠ 0 ∧
      f = PowerSeries.C (PowerSeries.constantCoeff f) + PowerSeries.X^m * U := by
  let z := PowerSeries.constantCoeff f
  let Y := f - PowerSeries.C z
  have hy : Y ≠ 0 := by
    intro he
    apply hn
    rw [show f = PowerSeries.C z from sub_eq_zero.mp he, aeval_hom, show aeval z h = 0 from hz,
      map_zero]
  have hu := PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hy
  have hd : PowerSeries.X ^ Y.order.toNat * Y.divXPowOrder = Y :=
    PowerSeries.X_pow_order_mul_divXPowOrder
  refine ⟨Y.order.toNat, Y.divXPowOrder, ?_, hu, ?_⟩
  · by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle, pow_zero, one_mul] at hd
    apply hu
    rw [hd]
    simp [Y,z]
  · rw [hd]
    exact (add_sub_cancel _ _).symm



/-- The first nonzero term of one composite, with the two exponents kept
separate so that comparing the paths also gives m₁ k₁ = m₂ k₂. -/
lemma firstTerm {f : PowerSeries R} (hz : aeval (PowerSeries.constantCoeff f) h = 0)
    (hn : aeval f h ≠ 0) :
    let z := PowerSeries.constantCoeff f
    ∃ (m k : ℕ) (U V : PowerSeries R) (a : R) (P : R[X]),
      0 < m ∧ 0 < k ∧ PowerSeries.constantCoeff U ≠ 0 ∧ a ≠ 0 ∧
      f = PowerSeries.C z + PowerSeries.X^m * U ∧
      aeval (C z + X) h = X^k * (C a + X*P) ∧
      aeval f h = PowerSeries.X^(m*k) * V ∧
      PowerSeries.constantCoeff V = a * (PowerSeries.constantCoeff U)^k := by
  intro z
  obtain ⟨m,U,hm,hu,hf⟩ := splitPath hz hn
  let Y := PowerSeries.X^m * U
  have hY : PowerSeries.constantCoeff Y = 0 := by simp [Y, zero_pow hm.ne']
  have hc : aeval f h = aeval Y (aeval (C z + X) h) :=
    (congrArg (fun x => aeval x h) hf).trans (translate z Y h)
  have hne : aeval (C z + X) h ≠ (0 : R[X]) := by
    intro he
    exact hn (by rw [hc, he, map_zero])
  have h0 := aeval_hom (evalRingHom (0 : R)) (C z + X) h
  have hz' : (aeval (C z + X) h).eval 0 = 0 := by
    simpa [show aeval z h = 0 from hz] using h0.symm
  obtain ⟨k,a,P,hk,ha,hP⟩ := splitPoly hne hz'
  refine ⟨m,k,U,U^k * (PowerSeries.C a + Y * aeval Y P),a,P,hm,hk,hu,ha,hf,hP,?_,?_⟩
  · rw [hc, hP, map_mul, map_pow, aeval_X, map_add, aeval_C, map_mul, aeval_X,
      show Y^k = PowerSeries.X^(m*k)*U^k by rw [pow_mul, ← mul_pow], mul_assoc]
    rfl
  · rw [map_mul, map_pow, map_add, PowerSeries.constantCoeff_C, map_mul, hY, zero_mul,
      add_zero, mul_comm]

/-- Compare lowest powers and their coefficients by cancelling powers of t. -/
lemma compare {m n : ℕ} {U V : PowerSeries R} (hu : PowerSeries.constantCoeff U ≠ 0)
    (hv : PowerSeries.constantCoeff V ≠ 0)
    (he : PowerSeries.X^m * U = PowerSeries.X^n * V) :
    m = n ∧ PowerSeries.constantCoeff U = PowerSeries.constantCoeff V := by
  have le {i j : ℕ} {A B : PowerSeries R} (ha : PowerSeries.constantCoeff A ≠ 0)
      (h : PowerSeries.X^i * A = PowerSeries.X^j * B) : j ≤ i := by
    by_contra! hlt
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hlt
    rw [hd, Nat.succ_eq_add_one, add_assoc, pow_add, mul_assoc] at h
    apply ha
    rw [PowerSeries.X_pow_mul_cancel h]
    simp
  have hmn := le_antisymm (le hv he.symm) (le hu he)
  subst n
  exact ⟨rfl, congrArg PowerSeries.constantCoeff (PowerSeries.X_pow_mul_cancel he)⟩

end SeriesExpansion

open SeriesExpansion
variable {p : ℕ} [Fact p.Prime] {h : ℤ[X]}

/-- Comparing first terms in (1.2) gives the last assertion of Lemma 6.1. -/
theorem SeriesSymmetricAt.toSymmetricAt (hs : SeriesSymmetricAt h p) : SymmetricAt h p := by
  obtain ⟨f,g,hf,hg,he,hn⟩ := hs
  have hn' : aeval g h ≠ 0 := fun h0 => hn (by rw [he,h0,neg_zero])
  obtain ⟨m,k,U,V,a,P,_,hk,hu,ha,_,hP,hV,hv⟩ := firstTerm hf hn
  obtain ⟨n,j,W,Z,b,Q,_,hj,hw,hb,_,hQ,hZ,hz⟩ := firstTerm hg hn'
  have hc := mul_ne_zero ha (pow_ne_zero k hu)
  have hd := mul_ne_zero hb (pow_ne_zero j hw)
  rw [hV,hZ, ← mul_neg] at he
  obtain ⟨_,ho⟩ := SeriesExpansion.compare
    (by rw [hv]; exact hc) (by rw [map_neg,hz]; exact neg_ne_zero.mpr hd) he
  rw [hv,map_neg,hz] at ho
  obtain ⟨L,hL⟩ := scale_expansion hP (PowerSeries.constantCoeff U)
  obtain ⟨M,hM⟩ := scale_expansion hQ (PowerSeries.constantCoeff W)
  refine ⟨_,PowerSeries.constantCoeff g,_,_,_,hu,hw,hc,k,j,hk,hj,L,M,hL,?_⟩
  rw [hM,ho,map_neg,neg_mul,neg_neg]

theorem SeriesSymmetry.toSymmetry (hs : SeriesSymmetry h) : Symmetry h := by
  obtain ⟨N,hN⟩ := hs
  exact ⟨N,fun p _ hp => (hN p hp).toSymmetricAt⟩

theorem SeriesStrongSymmetry.toStrongSymmetry (hs : SeriesStrongSymmetry h) : StrongSymmetry h :=
  fun p _ => (hs p).toSymmetricAt

end Intersective
