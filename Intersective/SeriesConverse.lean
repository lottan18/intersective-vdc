import Intersective.SeriesUnits

/-!
# Recovering formal paths at every prime

The proof in Section 7 already gives a direct construction at the primes
used in Appendix E. This file also treats a possible nonunit derivative, so
that statements using the earlier first-term formulation can be translated
in either direction even at exceptional primes. As in the simple-root
construction in the introduction we scale the parameter to avoid divisions
in the p-adic integer ring.
-/

open Polynomial
noncomputable section
namespace Intersective
namespace SeriesExpansion
variable {R : Type*} [CommRing R] {h : ℤ[X]}

/-- For D = ck, Taylor's formula gives
c(1 + DX)^k = c + D²F(X) with F(0)=0, F'(0)=1. -/
lemma normalize (c : R) (k : ℕ) :
    let D := c * k
    ∃ F : R[X], F.eval 0 = 0 ∧ F.derivative.eval 0 = 1 ∧
      C c * (1 + C D * X)^k = C c + C (D^2) * F := by
  intro D
  obtain ⟨A,hA⟩ := exists_mul_sq_add_linear_part_eq_eval_add
    (X^k : R[X][X]) 1 (C D * X)
  rw [derivative_X_pow] at hA
  simp only [eval_mul,eval_pow,eval_X,eval_C,one_pow,mul_one] at hA
  refine ⟨X + C c * (X^2 * A),by simp,by simp [derivative_mul],?_⟩
  rw [← hA]
  dsimp only [D]
  simp only [map_pow,map_mul,map_natCast]
  ring

/-- Lift the scaled equation using the simple zero of F. This also applies
when c or k is divisible by p. -/
lemma scaledLift {c B : R} {k : ℕ} (hB : (c * k)^2 ∣ B) (P : R[X]) :
    ∃ V : PowerSeries R,
      PowerSeries.C c * V^k + (PowerSeries.C B * PowerSeries.X) *
        V^(k+1) * aeval (PowerSeries.C B * PowerSeries.X * V) P = PowerSeries.C c := by
  let D := c * k
  obtain ⟨F,hF0,hF1,hF⟩ := normalize c k
  obtain ⟨b,hb⟩ := hB
  let Y := PowerSeries.C B * PowerSeries.X
  let L : (PowerSeries R)[X] := 1 + C (PowerSeries.C D) * X
  let Q := C (PowerSeries.C b) * L^(k+1) * (P.map PowerSeries.C).comp (C Y * L)
  obtain ⟨W,_,hw⟩ := implicitSeries hF0 (hF1.symm ▸ isUnit_one) Q
  let V := L.eval W
  have hQ : Q.eval W = PowerSeries.C b * V^(k+1) * aeval (Y * V) P := by
    rw [← eval_map_algebraMap]
    simp only [Q, eval_mul, eval_comp, eval_C, eval_pow]
    rfl
  rw [hQ] at hw
  have he := congrArg (aeval W) hF
  simp only [map_mul (aeval W (R := R)),map_pow (aeval W (R := R)),map_add,map_one,aeval_X,aeval_C] at he
  have hv : V = 1 + PowerSeries.C D * W := by simp [V,L]
  change PowerSeries.C c * (1 + PowerSeries.C D * W)^k =
    PowerSeries.C c + PowerSeries.C (D^2) * aeval W F at he
  rw [← hv] at he
  have hY : Y = PowerSeries.C (D^2) * PowerSeries.C b * PowerSeries.X := by
    dsimp only [Y]
    rw [hb, map_mul]
  refine ⟨V,?_⟩
  change PowerSeries.C c * V^k + Y * V^(k+1) * aeval (Y * V) P = PowerSeries.C c
  rw [he]
  calc
    _ = PowerSeries.C c + PowerSeries.C (D^2) *
        (aeval W F + PowerSeries.X * (PowerSeries.C b * V^(k+1) * aeval (Y * V) P)) := by
      rw [hY]
      ring
    _ = _ := by rw [hw, mul_zero,add_zero]

/-- A local leading term cX^k becomes the exact monomial c(Bt)^k after
a formal change of variable. -/
lemma scaledPath {z u c B : R} {k : ℕ} {P : R[X]}
    (he : aeval (C z + C u * X) h = C c * X^k + X^(k+1) * P)
    (hB : (c*k)^2 ∣ B) :
    ∃ U : PowerSeries R, aeval (PowerSeries.C z + PowerSeries.X * U) h =
      PowerSeries.C (c * B^k) * PowerSeries.X^k := by
  obtain ⟨V,hV⟩ := scaledLift hB P
  let Y := PowerSeries.C B * PowerSeries.X
  let φ := (aeval (Y*V) (R := R)).toRingHom
  have hX : φ X = Y*V := aeval_X _
  have hC (x : R) : φ (C x) = PowerSeries.C x := aeval_C _ _
  have h0 := aeval_hom φ (C z + C u * X) h
  rw [he, map_add, map_mul, hC, hC, hX, map_add, map_mul, map_pow, hC, hX, map_mul,
    map_pow, hX] at h0
  refine ⟨PowerSeries.C u * PowerSeries.C B * V, ?_⟩
  rw [show PowerSeries.X * (PowerSeries.C u * PowerSeries.C B * V) =
      PowerSeries.C u * (Y * V) by dsimp [Y]; ring, h0]
  calc
    _ = Y^k * (PowerSeries.C c * V^k + Y * V^(k+1) * aeval (Y*V) P) := by
      change PowerSeries.C c * (Y * V)^k + (Y * V)^(k+1) * aeval (Y*V) P = _
      rw [mul_pow Y V k,mul_pow Y V (k+1),pow_succ Y]
      ring
    _ = _ := by
      rw [hV,map_mul,map_pow]
      dsimp only [Y]
      rw [mul_pow]
      ring

/-- Use the same base B for both paths, with the other multiplicity as
exponent. -/
lemma scaledPower {z u c B : R} {k j : ℕ} {P : R[X]} (hj : 0 < j)
    (he : aeval (C z + C u * X) h = C c * X^k + X^(k+1) * P)
    (hB : (c*k)^2 ∣ B) :
    ∃ f : PowerSeries R, PowerSeries.constantCoeff f = z ∧
      aeval f h = PowerSeries.C (c * B^(j*k)) * PowerSeries.X^(j*k) := by
  have hd := hB.trans (dvd_pow_self B hj.ne')
  obtain ⟨U,hU⟩ := scaledPath he hd
  rw [pow_mul B]
  exact commonPower hj hU

end SeriesExpansion

open SeriesExpansion
variable {p : ℕ} [Fact p.Prime] {h : ℤ[X]}

/-- The converse to the first-term comparison, without any restriction on p. -/
theorem SymmetricAt.toSeriesSymmetricAt (hs : SymmetricAt h p) : SeriesSymmetricAt h p := by
  obtain ⟨z,w,u,v,c,_,_,hc,k,j,hk,hj,P,Q,hP,hQ⟩ := hs
  rw [← neg_mul, ← map_neg] at hQ
  let B := (c*k)^2 * ((-c)*j)^2
  have hb : B ≠ 0 := by
    dsimp only [B]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hc (Nat.cast_ne_zero.mpr hk.ne')))
      (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr hc) (Nat.cast_ne_zero.mpr hj.ne')))
  obtain ⟨f,hf,he⟩ := scaledPower (B := B) hj hP (dvd_mul_right _ _)
  obtain ⟨g,hg,he'⟩ := scaledPower (B := B) hk hQ (dvd_mul_left _ _)
  refine ⟨f,g,by rw [hf,expansion_root hk hP],by rw [hg,expansion_root hj hQ],?_,?_⟩
  · rw [he,he',Nat.mul_comm k j,neg_mul,map_neg,neg_mul,neg_neg]
  · rw [he]
    exact mul_ne_zero ((map_ne_zero_iff _ PowerSeries.C_injective).mpr
      (mul_ne_zero hc (pow_ne_zero _ hb))) (pow_ne_zero _ PowerSeries.X_ne_zero)

theorem seriesSymmetricAt_iff : SeriesSymmetricAt h p ↔ SymmetricAt h p :=
  ⟨SeriesSymmetricAt.toSymmetricAt, SymmetricAt.toSeriesSymmetricAt⟩

theorem seriesSymmetry_iff : SeriesSymmetry h ↔ Symmetry h := by
  refine ⟨SeriesSymmetry.toSymmetry,?_⟩
  rintro ⟨N,hN⟩
  exact ⟨N,fun p _ hp => (hN p hp).toSeriesSymmetricAt⟩

theorem seriesStrongSymmetry_iff : SeriesStrongSymmetry h ↔ StrongSymmetry h :=
  ⟨SeriesStrongSymmetry.toStrongSymmetry,fun hs p _ => (hs p).toSeriesSymmetricAt⟩

theorem cubic_series_symmetry (hd : h.natDegree = 3) (hi : Counting.IsIntersective h) :
    SeriesSymmetry h :=
  seriesSymmetry_iff.mpr (cubic_symmetry hd hi)

end Intersective
