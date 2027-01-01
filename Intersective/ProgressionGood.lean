import Intersective.ProgressionDepth
import Intersective.Opposite

/-! §7, Cases 2 and 3. Matched progressions at a good prime. -/
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Intersective
variable {p : ℕ} [Fact p.Prime] {h : ℤ[X]}

/-- Both complete sums equal p^m for m ≤ D, are conjugates throughout
the transition range, and vanish for m > D+s. -/
structure Matched (F G : ℤ_[p][X]) (D s : ℕ) (c : ℤ_[p]) : Prop where
  depth : HasDepth c D
  left : LinearPhase F (D+s) c
  right : LinearPhase G (D+s) (-c)

namespace Matched
variable {F G : ℤ_[p][X]} {D s : ℕ} {c a : ℤ_[p]}

theorem conjugate (h : Matched F G D s c) (ha : IsUnit a) (m : ℕ) :
    completeSum F a m = conj (completeSum G a m) :=
  conjugate_progressions h.left h.right ha m

theorem full (h : Matched F G D s c) (ha : IsUnit a) {m : ℕ} (hm : m ≤ D) :
    completeSum F a m = (p : ℂ)^m ∧ completeSum G a m = (p : ℂ)^m := by
  have hc : PadicInt.toZModPow m c = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact h.depth.dvd hm
  rw [progression_sum h.left ha, progression_sum h.right ha]
  simp [show m ≤ D+s by omega, hc, AddChar.map_zero_eq_one]

theorem vanish (h : Matched F G D s c) (ha : IsUnit a) {m : ℕ} (hm : D+s < m) :
    completeSum F a m = 0 ∧ completeSum G a m = 0 := by
  rw [progression_sum h.left ha, progression_sum h.right ha]
  simp [hm.not_ge]

end Matched

theorem matched_pair {z w u v c t : ℤ_[p]} {k j e s d a b : ℕ} {P Q : ℤ_[p][X]}
    (he : aeval (C z + C u * X) h = C c * X^k + X^(k+1) * P)
    (hf : aeval (C w + C v * X) h = C (-c) * X^j + X^(j+1) * Q)
    (hc : HasDepth c d) (hk : HasDepth (k : ℤ_[p]) a) (hj : HasDepth (j : ℤ_[p]) b)
    (hk0 : 1 ≤ k) (hj0 : 1 ≤ j) (hs : 1 + 2 * max a b ≤ s)
    (he' : d+s ≤ e) (ht : IsUnit t) :
    Matched (progressionPairPhase h z u t e j (s-a)) (progressionPairPhase h w v t e k (s-b))
      (d + e*(k*j)) s (c * ((p : ℤ_[p])^e * t)^(k*j)) := by
  refine ⟨hc.mul ((base_depth ht e).pow _),
    pair_phase_linear he hc hk hj0 (by omega) he' ht,?_⟩
  rw [Nat.mul_comm k j, ← neg_mul]
  exact pair_phase_linear hf hc.neg hj hk0 (by omega) he' ht

/-- The first nonvanishing term cannot have index greater than the degree. -/
lemma expansion_degree {z u c : ℤ_[p]} {k : ℕ} {P : ℤ_[p][X]} (hc : c ≠ 0)
    (he : aeval (C z + C u * X) h = C c * X^k + X^(k+1) * P) :
    k ≤ h.natDegree := by
  have hdeg : (C z + C u * X).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le (by simp)
    exact (natDegree_C_mul_le u X).trans (by simp)
  have hne : (aeval (C z + C u * X) h).coeff k ≠ 0 := by
    rw [he, coeff_add, coeff_C_mul_X_pow, coeff_X_pow_mul']
    simpa using hc
  apply (le_natDegree_of_ne_zero hne).trans
  rw [← aeval_map_algebraMap ℤ_[p], ← comp_eq_aeval]
  apply natDegree_comp_le.trans
  simpa using Nat.mul_le_mul
    (natDegree_map_le (f := algebraMap ℤ ℤ_[p]) (p := h)) hdeg

/-- Case 2. The extra d+s factors of p in the base are fixed once
the local expansion is chosen. This works even if p divides k or j. -/
theorem case_two (hs : SymmetricAt h p) :
    ∃ (z w u v c : ℤ_[p]) (k j : ℕ), u ≠ 0 ∧ v ≠ 0 ∧ c ≠ 0 ∧
      k ∈ Icc 1 h.natDegree ∧ j ∈ Icc 1 h.natDegree ∧
      ∀ (n : ℕ) (t : ℤ_[p]), IsUnit t →
        let a := (k : ℤ_[p]).valuation
        let b := (j : ℤ_[p]).valuation
        let s := 1 + 2 * max a b
        let e := n - 1 + (c.valuation + s)
        Matched (progressionPairPhase h z u t e j (s-a)) (progressionPairPhase h w v t e k (s-b))
          (c.valuation + e*(k*j)) s (c * ((p : ℤ_[p])^e * t)^(k*j)) := by
  obtain ⟨z,w,u,v,c,hu,hv,hc,k,j,hk,hj,P,Q,hP,hQ⟩ := hs
  rw [← neg_mul, ← map_neg] at hQ
  refine ⟨z,w,u,v,c,k,j,hu,hv,hc,mem_Icc.mpr ⟨hk,expansion_degree hc hP⟩,
    mem_Icc.mpr ⟨hj,expansion_degree (neg_ne_zero.mpr hc) hQ⟩,?_⟩
  intro n t ht
  exact matched_pair hP hQ (HasDepth.of_ne_zero hc)
    (HasDepth.of_ne_zero (Nat.cast_ne_zero.mpr hk.ne'))
    (HasDepth.of_ne_zero (Nat.cast_ne_zero.mpr hj.ne')) hk hj le_rfl
    (Nat.le_add_left _ _) ht

/-- Case 3. The unit pair at a large prime allows e = n−1 and s = 1. -/
theorem case_three (hs : SymmetricAt h p) (hg : GoodReduction h p) (hlt : h.natDegree < p) :
    ∃ (z w u v c : ℤ_[p]) (k j : ℕ), IsUnit u ∧ IsUnit v ∧ IsUnit c ∧
      k ∈ Icc 1 h.natDegree ∧ j ∈ Icc 1 h.natDegree ∧
      ∀ n : ℕ, 2 ≤ n → ∀ t : ℤ_[p], IsUnit t →
        Matched (progressionPairPhase h z u t (n-1) j 1) (progressionPairPhase h w v t (n-1) k 1)
          ((n-1)*(k*j)) 1 (c * ((p : ℤ_[p])^(n-1) * t)^(k*j)) := by
  obtain ⟨z,w,a,b,u,v,k,j,hk,hj,P,Q,ha,hb,hu,hv,hP,hQ,ho⟩ := hs.unit_pair hg
  obtain ⟨L,hL⟩ := scale_expansion hP u
  obtain ⟨M,hM⟩ := scale_expansion hQ v
  have hc := ha.mul (hu.pow k)
  refine ⟨z,w,u,v,a*u^k,k,j,hu,hv,hc,hk,hj,?_⟩
  intro n hn t ht
  rw [show b*v^j = -(a*u^k) by rw [ho,neg_neg]] at hM
  obtain ⟨hk0,hk1⟩ := mem_Icc.mp hk
  obtain ⟨hj0,hj1⟩ := mem_Icc.mp hj
  simpa only [Nat.zero_add, Nat.sub_zero] using
    matched_pair (e := n-1) (s := 1) hL hM (HasDepth.of_unit hc)
      (HasDepth.of_small_nat hk0 (hk1.trans_lt hlt))
      (HasDepth.of_small_nat hj0 (hj1.trans_lt hlt)) hk0 hj0 (by decide) (by omega) ht

end Intersective
