import Intersective.ProgressionGood
import Intersective.ProgressionPairs

/-!
# Choosing perturbations for the local progression pairs

The parameters depend only on the prime. At small good primes we move toward the
roots by a fixed extra number of powers of p. We choose the same simple
root twice whenever one exists, so that s ≤ k₁ k₂ even for small p.
-/
noncomputable section
open Polynomial Finset
namespace Intersective.Paired
variable {p : ℕ} [hp : Fact p.Prime] {h : ℤ[X]}

/-- The base has exponent n + e, where n = νₚ(v) − 1.
The extra shift e vanishes at large primes. The two exponents in the perturbations
are α and β. The depths of u, v and c are i, j and d respectively. -/
structure Perturbation (h : ℤ[X]) (p : ℕ) [Fact p.Prime] where
  z : ℤ_[p]
  w : ℤ_[p]
  u : ℤ_[p]
  v : ℤ_[p]
  c : ℤ_[p]
  k : ℕ
  l : ℕ
  α : ℕ
  β : ℕ
  i : ℕ
  j : ℕ
  d : ℕ
  e : ℕ
  s : ℕ
  hu : HasDepth u i
  hv : HasDepth v j
  hc : HasDepth c d
  hk : k ∈ Icc 1 h.natDegree
  hl : l ∈ Icc 1 h.natDegree
  ha : 0 < α
  hb : 0 < β
  hs : s ≤ k*l
  hs' : h.natDegree < p → s = 1
  pair : ∀ (n : ℕ), 0 < n + e → ∀ t : ℤ_[p], IsUnit t →
    Matched (progressionPairPhase h z u t (n+e) l α)
      (progressionPairPhase h w v t (n+e) k β)
      (d + (n+e)*(k*l)) s (c * ((p : ℤ_[p])^(n+e) * t)^(k*l))

namespace Perturbation

/-- Unit coefficients and no preliminary shift. -/
def Unshifted (D : Perturbation h p) : Prop :=
  D.i = 0 ∧ D.j = 0 ∧ D.d = 0 ∧ D.e = 0 ∧ D.α = 1 ∧ D.β = 1

private theorem simple_of_linear {z u c : ℤ_[p]} {P : ℤ_[p][X]} (hc : c ≠ 0)
    (he : aeval (C z + C u * X) h = C c * X^1 + X^(1+1) * P) :
    aeval z h = 0 ∧ aeval z h.derivative ≠ 0 := by
  refine ⟨expansion_root (by decide) he, ?_⟩
  rw [← aeval_map_algebraMap ℤ_[p], ← comp_eq_aeval] at he
  have hd := congrArg (fun F : ℤ_[p][X] => eval 0 (derivative F)) he
  simp [derivative_comp, derivative_map, eval_comp, derivative_mul] at hd
  intro hn
  rw [← eval_map_algebraMap] at hn
  simp only [algebraMap_int_eq] at hn
  exact hc (by simpa [hn] using hd.symm)

private theorem simple_pair {z : ℤ_[p]} (hz : aeval z h = 0)
    (hd : aeval z h.derivative ≠ 0) :
    ∃ (c : ℤ_[p]) (P Q : ℤ_[p][X]), c ≠ 0 ∧
      aeval (C z + C (1 : ℤ_[p]) * X) h = C c * X^1 + X^(1+1) * P ∧
      aeval (C z + C (-1 : ℤ_[p]) * X) h = C (-c) * X^1 + X^(1+1) * Q := by
  have hv : X ∣ aeval (C z + X) h := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, translated_at_zero, hz]
  obtain ⟨A,hA⟩ := hv
  rw [← translated_at_zero h.derivative, ← translated_derivative, hA, derivative_mul] at hd
  have hc : eval 0 A ≠ 0 := by simpa using hd
  obtain ⟨P,hP⟩ := X_dvd_sub_C (p := A)
  rw [coeff_zero_eq_eval_zero] at hP
  have h' : aeval (C z + X) h = X^1 * (C (eval 0 A) + X * P) := by
    rw [pow_one, hA, ← hP, add_sub_cancel]
  obtain ⟨Q,hQ⟩ := scale_expansion h' 1
  obtain ⟨R,hR⟩ := scale_expansion h' (-1)
  exact ⟨_,Q,R,hc,by simpa using hQ,by simpa using hR⟩

/-- If either exponent can be taken equal to one, we may take both equal
to one by using the same root with opposite directions. -/
private theorem choose_pair (hs : SymmetricAt h p) :
    ∃ (z w u v c : ℤ_[p]) (k l : ℕ) (P Q : ℤ_[p][X]),
      u ≠ 0 ∧ v ≠ 0 ∧ c ≠ 0 ∧ 0 < k ∧ 0 < l ∧
      (k = 1 ∧ l = 1 ∨ 2 ≤ k ∧ 2 ≤ l) ∧
      aeval (C z + C u * X) h = C c * X^k + X^(k+1) * P ∧
      aeval (C w + C v * X) h = C (-c) * X^l + X^(l+1) * Q := by
  by_cases hz : ∃ z : ℤ_[p], aeval z h = 0 ∧ aeval z h.derivative ≠ 0
  · obtain ⟨z,hz,hd⟩ := hz
    obtain ⟨c,P,Q,hc,hP,hQ⟩ := simple_pair hz hd
    exact ⟨z,z,1,-1,c,1,1,P,Q,one_ne_zero,neg_ne_zero.mpr one_ne_zero,hc,
      by decide, by decide, Or.inl ⟨rfl,rfl⟩, hP,hQ⟩
  obtain ⟨z,w,u,v,c,hu,hv,hc,k,l,hk,hl,P,Q,hP,hQ⟩ := hs
  rw [← neg_mul, ← map_neg] at hQ
  refine ⟨z,w,u,v,c,k,l,P,Q,hu,hv,hc,hk,hl,Or.inr ⟨?_,?_⟩,hP,hQ⟩
  · by_contra hn
    rw [show k = 1 by omega] at hP
    exact hz ⟨z,simple_of_linear hc hP⟩
  · by_contra hn
    rw [show l = 1 by omega] at hQ
    exact hz ⟨w,simple_of_linear (neg_ne_zero.mpr hc) hQ⟩

private theorem valuation_lt {k : ℕ} (hk : 0 < k) : (k : ℤ_[p]).valuation < k := by
  have hd := (HasDepth.of_ne_zero (Nat.cast_ne_zero.mpr hk.ne' : (k : ℤ_[p]) ≠ 0)).dvd le_rfl
  have hd' : (p:ℤ)^((k:ℤ_[p]).valuation) ∣ (k:ℤ) := by
    rw [← PadicInt.pow_p_dvd_int_iff]
    simpa using hd
  exact Nat.lt_of_pow_dvd_right hk.ne' hp.out.two_le (by exact_mod_cast hd')

private theorem valuation_small {k : ℕ} (hk : 0 < k) (hl : k < p) :
    (k : ℤ_[p]).valuation = 0 := by
  have hd := (HasDepth.of_ne_zero (Nat.cast_ne_zero.mpr hk.ne' : (k : ℤ_[p]) ≠ 0)).dvd le_rfl
  by_contra hn
  have hdiv := (dvd_pow_self _ hn).trans hd
  have hdiv' : (p:ℤ) ∣ (k:ℤ) := by
    simpa using (PadicInt.pow_p_dvd_int_iff (p := p) 1 k).mp (by simpa using hdiv)
  exact Nat.not_dvd_of_pos_of_lt hk hl (by exact_mod_cast hdiv')

/-- The width of the transition range is no larger than
the spacing between successive thresholds. -/
theorem width_le {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (h : k = 1 ∧ l = 1 ∨ 2 ≤ k ∧ 2 ≤ l) :
    1 + 2 * max (k : ℤ_[p]).valuation (l : ℤ_[p]).valuation ≤ k*l := by
  have hk' := valuation_lt (p := p) hk
  have hl' := valuation_lt (p := p) hl
  rcases h with ⟨rfl,rfl⟩|⟨ha,hb⟩
  · omega
  have := Nat.mul_le_mul_left k hb
  have := Nat.mul_le_mul_right l ha
  omega

theorem small (hs : SymmetricAt h p) :
    ∃ D : Perturbation h p, 0 < D.e := by
  obtain ⟨z,w,u,v,c,k,l,P,Q,hu,hv,hc,hk,hl,hh,hP,hQ⟩ := choose_pair hs
  let a := (k : ℤ_[p]).valuation
  let b := (l : ℤ_[p]).valuation
  let s := 1 + 2 * max a b
  let e := c.valuation + s
  have hk' := expansion_degree hc hP
  have hl' := expansion_degree (neg_ne_zero.mpr hc) hQ
  have hs' : h.natDegree < p → s = 1 := by
    intro hlt
    simp [s,a,b,valuation_small hk (hk'.trans_lt hlt),valuation_small hl (hl'.trans_lt hlt)]
  have hm (n : ℕ) (_ : 0 < n + e) (t : ℤ_[p]) (ht : IsUnit t) :=
    matched_pair (e := n+e) (s := s) hP hQ (HasDepth.of_ne_zero hc)
      (HasDepth.of_ne_zero (Nat.cast_ne_zero.mpr hk.ne'))
      (HasDepth.of_ne_zero (Nat.cast_ne_zero.mpr hl.ne')) hk hl le_rfl
      (Nat.le_add_left _ _) ht
  refine ⟨⟨z,w,u,v,c,k,l,s-a,s-b,_,_,_,e,s,HasDepth.of_ne_zero hu,
    HasDepth.of_ne_zero hv,HasDepth.of_ne_zero hc,mem_Icc.mpr ⟨hk,hk'⟩,
    mem_Icc.mpr ⟨hl,hl'⟩,?_,?_,width_le hk hl hh,hs',hm⟩,?_⟩
  · unfold s; omega
  · unfold s; omega
  · change 0 < e
    unfold e s
    omega

theorem large (hs : SymmetricAt h p) (hg : GoodReduction h p) (hlt : h.natDegree < p) :
    ∃ D : Perturbation h p, D.Unshifted := by
  obtain ⟨z,w,u,v,c,k,l,hu,hv,hc,hk,hl,hpair⟩ := case_three hs hg hlt
  have hm (n : ℕ) (hn : 0 < n + 0) (t : ℤ_[p]) (ht : IsUnit t) :=
    hpair (n+1) (by omega) t ht
  exact ⟨⟨z,w,u,v,c,k,l,1,1,0,0,0,0,1,HasDepth.of_unit hu,
    HasDepth.of_unit hv,HasDepth.of_unit hc,hk,hl,by decide,by decide,
    Nat.mul_pos (mem_Icc.mp hk).1 (mem_Icc.mp hl).1,fun _ => rfl,
    fun n hn t ht => by simpa using hm n hn t ht⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Perturbation
end Intersective.Paired
