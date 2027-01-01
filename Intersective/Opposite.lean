import Intersective.LocalSymmetry
import Intersective.Jet

/-! Appendix G(i). A good prime gives opposite digits. Conversely,
opposite digits lift to a pair of expansions witnessing symmetry. -/
noncomputable section
open Polynomial Finset
namespace Intersective
variable {p : ℕ} [Fact p.Prime] {h : ℤ[X]}

/-- A local root and a nonzero scaling at a good reduction prime
determine the leading term even when the scaling is divisible by p. -/
theorem identify_leading (hg : GoodReduction h p) {z u c : ℤ_[p]} {r : ℕ} {P : ℤ_[p][X]}
    (hu : u ≠ 0) (hc : c ≠ 0) (hr : 0 < r)
    (he : aeval (C z + C u * X) h = C c * X^r + X^(r+1) * P) :
    ∃ a : ℤ_[p], IsUnit a ∧ c = a * u^r ∧ r ≤ h.natDegree ∧
      ∃ L : ℤ_[p][X], aeval (C z + X) h = X^r * (C a + X * L) := by
  obtain ⟨s,a,L,_,hs,ha,hL⟩ := hg.expand z (expansion_root hr he)
  obtain ⟨Q,hQ⟩ := scale_expansion hL u
  obtain ⟨rfl,hc'⟩ := leading_unique hc (mul_ne_zero ha.ne_zero (pow_ne_zero s hu))
    (he.symm.trans hQ)
  exact ⟨a,ha,hc',hs,L,hL⟩

/-- The strong version of the normalization in Section 7, retaining
the same roots, multiplicities, and opposite signs. -/
theorem SymmetricAt.unit_pair (hg : GoodReduction h p) (hs : SymmetricAt h p) :
    ∃ z w a b U V : ℤ_[p], ∃ r s : ℕ, r ∈ Icc 1 h.natDegree ∧ s ∈ Icc 1 h.natDegree ∧
    ∃ L M : ℤ_[p][X], IsUnit a ∧ IsUnit b ∧ IsUnit U ∧ IsUnit V ∧
    aeval (C z + X) h = X^r * (C a + X * L) ∧
    aeval (C w + X) h = X^s * (C b + X * M) ∧
    a * U^r = -(b * V^s) := by
  obtain ⟨z,w,u,v,c,hu,hv,hc,r,s,hr,hs',P,Q,hP,hQ⟩ := hs
  rw [← neg_mul, ← map_neg] at hQ
  obtain ⟨a,ha,he,hrk,L,hL⟩ := identify_leading hg hu hc hr hP
  obtain ⟨b,hb,hf,hsk,M,hM⟩ := identify_leading hg hv (neg_ne_zero.mpr hc) hs' hQ
  obtain ⟨U,V,hU,hV,hUV⟩ := units_of_opposite ha hb hu hv (show a * u^r = -(b * v^s) by rw [← he, ← hf, neg_neg])
  exact ⟨z,w,a,b,U,V,r,s,mem_Icc.mpr ⟨hr,hrk⟩,mem_Icc.mpr ⟨hs',hsk⟩,L,M,
    ha,hb,hU,hV,hL,hM,hUV⟩

theorem opposite_of_symmetric (hg : GoodReduction h p) (hd : CosetDescription h p)
    (hs : SymmetricAt h p) : ∃ x ∈ firstDigits h p, -x ∈ firstDigits h p := by
  obtain ⟨z,w,a,b,U,V,r,s,hr,hs,L,M,ha,hb,hU,hV,hL,hM,hUV⟩ := hs.unit_pair hg
  obtain ⟨hz,hz'⟩ := jet_of_expansion ha hL
  obtain ⟨hw,hw'⟩ := jet_of_expansion hb hM
  refine ⟨PadicInt.toZMod (a*U^r), (hd _).mpr
    ⟨r,hr,_,_,hz,residue_ne_zero_iff_unit.mpr hU,by rw [hz', map_mul, map_pow]⟩, ?_⟩
  rw [hUV,map_neg,neg_neg]
  exact (hd _).mpr ⟨s,hs,_,_,hw,residue_ne_zero_iff_unit.mpr hV,by rw [hw',map_mul,map_pow]⟩

/-- Realize a first digit as the reduction of a scaled leading coefficient. -/
theorem lift_first_digit (hg : GoodReduction h p) (hd : CosetDescription h p)
    {x : ZMod p} (hx : x ∈ firstDigits h p) :
    ∃ (z a U : ℤ_[p]) (r : ℕ) (L : ℤ_[p][X]), 1 ≤ r ∧ r ≤ h.natDegree ∧
      IsUnit a ∧ IsUnit U ∧ aeval (C z + X) h = X^r * (C a + X * L) ∧
      PadicInt.toZMod (a * U^r) = x := by
  obtain ⟨r,hr,z,u,hz,hu,hx⟩ := (hd _).mp hx
  obtain ⟨w,rfl,_,s,a,L,hs,hsk,ha,hL⟩ := hg.lift z (hz.isRoot (mem_Icc.mp hr).1)
  obtain ⟨hw,he⟩ := jet_of_expansion ha hL
  obtain rfl := hz.unique hw
  refine ⟨w,a,(u.val : ℤ_[p]),r,L,hs,hsk,ha,residue_ne_zero_iff_unit.mp ?_,hL,?_⟩
  · simpa using hu
  · simp [hx,he]

theorem symmetric_of_opposite (hg : GoodReduction h p) (hd : CosetDescription h p)
    (hk : h.natDegree < p) {x : ZMod p} (hx : x ∈ firstDigits h p) (hn : -x ∈ firstDigits h p) :
    SymmetricAt h p := by
  obtain ⟨z,a,U,r,L,hr,hrk,ha,hU,hL,hx⟩ := lift_first_digit hg hd hx
  obtain ⟨w,b,V,s,M,hs,_,hb,hV,hM,hn⟩ := lift_first_digit hg hd hn
  have h0 : PadicInt.toZMod (a * U^r + b * V^s) = 0 := by rw [map_add,hx,hn,add_neg_cancel]
  obtain ⟨u,hu,_,he⟩ := correct_unit hr (hrk.trans_lt hk) ha hU h0
  obtain ⟨P,hP⟩ := scale_expansion hL u
  obtain ⟨Q,hQ⟩ := scale_expansion hM V
  refine ⟨z,w,u,V,a*u^r,hu.ne_zero,hV.ne_zero,mul_ne_zero ha.ne_zero (pow_ne_zero _ hu.ne_zero),
    r,s,hr,hs,P,Q,hP,?_⟩
  rw [hQ,eq_neg_of_add_eq_zero_left he, map_neg, neg_mul,neg_neg]

theorem symmetry_iff_opposite (hg : GoodReduction h p) (hd : CosetDescription h p)
    (hk : h.natDegree < p) :
    SymmetricAt h p ↔ ∃ x ∈ firstDigits h p, -x ∈ firstDigits h p :=
  ⟨opposite_of_symmetric hg hd, fun ⟨_,hx,hn⟩ => symmetric_of_opposite hg hd hk hx hn⟩

end Intersective
