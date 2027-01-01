import Intersective.SeriesConverse
import Intersective.Lifting
import Intersective.GaloisTriples

/-! # Lemma 6.1. Characterization of good primes

These are local equivalences at the same prime p. The formal paths
give opposite leading terms even at exceptional primes. Only after
excluding finitely many primes do we require the scalars to be units.
-/

noncomputable section
open Filter Polynomial Finset
namespace Intersective

namespace GoodPrime

/-- Multiplicity in the coefficient ring where the root is taken. -/
def mult {R : Type} [CommRing R] (h : ℤ[X]) (z : R) : ℕ :=
  (h.map (algebraMap ℤ R)).rootMultiplicity z

/-- The coefficient of X^k in h(z+X), with k the multiplicity at z. -/
def leading {R : Type} [CommRing R] (h : ℤ[X]) (z : R) : R :=
  aeval z (hasseDeriv (mult h z) h)

/-- Part (ii), parametrized so the same predicate also expresses the
last assertion of the lemma with nonzero scalars. The roots may agree. -/
def LeadingPair (h : ℤ[X]) (p : ℕ) [Fact p.Prime] (P : ℤ_[p] → Prop) : Prop :=
  ∃ z w u v c : ℤ_[p], aeval z h = 0 ∧ aeval w h = 0 ∧ P u ∧ P v ∧ P c ∧
    leading h z * u ^ mult h z = c ∧ leading h w * v ^ mult h w = -c

/-- Part (iii), the single gcd-power equation in the residue field. -/
def ResidueTriple (h : ℤ[X]) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ z w t : ZMod p, aeval z h = 0 ∧ aeval w h = 0 ∧
    t ^ Nat.gcd (mult h z) (mult h w) = -(leading h z) / leading h w

variable {h : ℤ[X]} {p : ℕ} [Fact p.Prime]

/-- Lower Taylor coefficients vanish and the indicated one is nonzero,
so its index really is the root multiplicity. -/
private theorem mult_of_jets {R : Type} [CommRing R] {z : R} {r : ℕ}
    (hz : ∀ i < r, aeval z (hasseDeriv i h) = 0)
    (hne : aeval z (hasseDeriv r h) ≠ 0) :
    mult h z = r := by
  let T : R[X] := aeval (C z + X) h
  have ht : T = (h.map (algebraMap ℤ R)).comp (X + C z) := by
    unfold T
    rw [aeval_eq_aeval_map (φ := algebraMap ℤ R) (Subsingleton.elim ..),
      ← comp_eq_aeval, add_comm]
  have hc (i : ℕ) : T.coeff i = aeval z (hasseDeriv i h) := translated_coeff h z i
  have hr : T.coeff r ≠ 0 := by rwa [hc]
  have ht0 : T ≠ 0 := fun hT => hr (by rw [hT, coeff_zero])
  rw [mult, rootMultiplicity_eq_natTrailingDegree, ← ht]
  apply le_antisymm (natTrailingDegree_le_of_ne_zero hr)
  exact le_of_not_gt fun hlt =>
    (coeff_natTrailingDegree_ne_zero.mpr ht0) ((hc _).trans (hz _ hlt))

private theorem expansion_data {R : Type} [CommRing R] {z a : R} {r : ℕ} {P : R[X]}
    (ha : a ≠ 0) (he : aeval (C z + X) h = X^r * (C a + X * P)) :
    mult h z = r ∧ leading h z = a := by
  have hc (i : ℕ) : aeval z (hasseDeriv i h) = (X^r * (C a + X * P)).coeff i := by
    rw [← translated_coeff, he]
  have hr : aeval z (hasseDeriv r h) = a := by
    rw [hc, coeff_X_pow_mul']
    simp
  have hm : mult h z = r := by
    refine mult_of_jets (fun i hi => ?_) (hr ▸ ha)
    rw [hc, coeff_X_pow_mul', ite_eq_right hi.not_ge]
  exact ⟨hm, by rw [leading, hm, hr]⟩

/-- At a prime of good reduction, normalization preserves the leading
equations and gives unit scalars. -/
theorem unit_pair_iff (hg : GoodReduction h p) :
    SeriesSymmetricAt h p ↔ LeadingPair h p IsUnit := by
  constructor
  · intro hpath
    obtain ⟨z,w,a,b,u,v,r,s,hr,hs,P,Q,ha,hb,hu,hv,hP,hQ,he⟩ :=
      hpath.toSymmetricAt.unit_pair hg
    obtain ⟨hrz,haz⟩ := expansion_data ha.ne_zero hP
    obtain ⟨hsw,hbw⟩ := expansion_data hb.ne_zero hQ
    obtain ⟨_,hP'⟩ := scale_expansion hP u
    obtain ⟨_,hQ'⟩ := scale_expansion hQ v
    refine ⟨z,w,u,v,a*u^r,expansion_root (mem_Icc.mp hr).1 hP',
      expansion_root (mem_Icc.mp hs).1 hQ',hu,hv,ha.mul (hu.pow r),?_,?_⟩
    · rw [hrz,haz]
    · rw [hsw,hbw,he,neg_neg]
  · rintro ⟨z,w,u,v,c,hz,hw,hu,hv,hc,h₁,h₂⟩
    obtain ⟨r,a,P,hr,_,ha,hP⟩ := hg.expand z hz
    obtain ⟨s,b,Q,hs,_,hb,hQ⟩ := hg.expand w hw
    obtain ⟨hrz,haz⟩ := expansion_data ha.ne_zero hP
    obtain ⟨hsw,hbw⟩ := expansion_data hb.ne_zero hQ
    rw [hrz,haz] at h₁
    rw [hsw,hbw] at h₂
    obtain ⟨R,hR⟩ := scale_expansion hP u
    obtain ⟨S,hS⟩ := scale_expansion hQ v
    apply SymmetricAt.toSeriesSymmetricAt
    exact ⟨z,w,u,v,c,hu.ne_zero,hv.ne_zero,hc.ne_zero,r,s,hr,hs,R,S,
      by rw [hR,h₁],by rw [hS,h₂,map_neg,neg_mul]⟩

/-- Lift a residue root before reading off its order. This also excludes
the zero polynomial modulo p whenever a residue root is present. -/
private theorem residue_root (hg : GoodReduction h p) {z : ZMod p} (hz : aeval z h = 0) :
    mult h z ∈ Icc 1 h.natDegree ∧ Galois.Root h (mult h z) z := by
  obtain ⟨x,rfl,_,r,a,P,hr,hr',ha,hP⟩ := hg.lift z hz
  obtain ⟨hh,_⟩ := jet_of_expansion ha hP
  rw [mult_of_jets (z := PadicInt.toZMod x) (h := h) hh.1 hh.2]
  exact ⟨mem_Icc.mpr ⟨hr,hr'⟩, hh⟩

private theorem triple_iff (hg : GoodReduction h p) :
    ResidueTriple h p ↔ Galois.Solvable h (ZMod p) := by
  constructor
  · rintro ⟨z,w,t,hz,hw,ht⟩
    obtain ⟨hr,hzr⟩ := residue_root hg hz
    obtain ⟨hs,hws⟩ := residue_root hg hw
    exact ⟨_,hr,_,hs,z,w,t,hzr,hws,ht⟩
  · rintro ⟨r,hr,s,hs,z,w,t,hz,hw,ht⟩
    refine ⟨z,w,t,hz.eval_zero (mem_Icc.mp hr).1,hw.eval_zero (mem_Icc.mp hs).1,?_⟩
    unfold leading
    rw [mult_of_jets hz.1 hz.2, mult_of_jets hw.1 hw.2]
    exact ht

/-- Clearing the nonzero denominator in the gcd equation gives the
finite polynomial system used in the digit calculation. -/
private theorem soluble_iff_triple_system :
    Soluble h p ↔ Galois.Solvable h (ZMod p) := by
  constructor
  · rintro ⟨r,hr,s,hs,z,w,t,b,hz,hw,he,hb⟩
    have hne : b * t * jet h r z * jet h s w ≠ 0 := by rw [hb]; exact one_ne_zero
    obtain ⟨hne, hw'⟩ := mul_ne_zero_iff.mp hne
    have hz' := right_ne_zero_of_mul hne
    refine ⟨r,hr,s,hs,z,w,t,⟨hz,hz'⟩,⟨hw,hw'⟩,?_⟩
    change t ^ Nat.gcd r s = -jet h r z / jet h s w
    rw [eq_div_iff hw', mul_comm]
    exact eq_neg_of_add_eq_zero_right he
  · rintro ⟨r,hr,s,hs,z,w,t,hz,hw,ht⟩
    have hz' : jet h r z ≠ 0 := hz.2
    have hw' : jet h s w ≠ 0 := hw.2
    change t ^ Nat.gcd r s = -jet h r z / jet h s w at ht
    have ht' : t ≠ 0 := by
      intro he
      rw [he,zero_pow (Nat.gcd_pos_of_pos_left s (mem_Icc.mp hr).1).ne'] at ht
      exact div_ne_zero (neg_ne_zero.mpr hz') hw' ht.symm
    refine ⟨r,hr,s,hs,z,w,t,(t * jet h r z * jet h s w)⁻¹,hz.1,hw.1,?_,?_⟩
    · rw [mul_comm (jet h s w), (eq_div_iff hw').mp ht, add_neg_cancel]
    · rw [mul_assoc, mul_assoc, ← mul_assoc t]
      exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero ht' hz') hw')

theorem triple_iff_digits (hg : GoodReduction h p) :
    ResidueTriple h p ↔ ∃ x ∈ firstDigits h p, -x ∈ firstDigits h p :=
  (triple_iff hg).trans
    (soluble_iff_triple_system.symm.trans (soluble_iff_opposites (coset_description hg)))

/-- At an arbitrary prime compare the actual first terms of the two
series. The resulting leading coefficients need only be nonzero. -/
theorem nonzero_pair (hs : SeriesSymmetricAt h p) :
    LeadingPair h p (fun x => x ≠ 0) := by
  obtain ⟨f,g,hf,hg,he,hn⟩ := hs
  have hn' : aeval g h ≠ 0 := fun h0 => hn (by rw [he,h0,neg_zero])
  obtain ⟨m,r,U,V,a,P,_,_,hu,ha,_,hP,hV,hv⟩ := SeriesExpansion.firstTerm hf hn
  obtain ⟨n,s,W,Z,b,Q,_,_,hw,hb,_,hQ,hZ,hz⟩ := SeriesExpansion.firstTerm hg hn'
  obtain ⟨hr,ha'⟩ := expansion_data ha hP
  obtain ⟨hs,hb'⟩ := expansion_data hb hQ
  have hc := mul_ne_zero ha (pow_ne_zero r hu)
  have hd := mul_ne_zero hb (pow_ne_zero s hw)
  rw [hV,hZ,← mul_neg] at he
  obtain ⟨_,ho⟩ := SeriesExpansion.compare
    (by rw [hv]; exact hc) (by rw [map_neg,hz]; exact neg_ne_zero.mpr hd) he
  rw [hv,map_neg,hz] at ho
  refine ⟨_,_,_,_,_,hf,hg,hu,hw,hc,?_,?_⟩
  · rw [hr,ha']
  · rw [hs,hb',ho,neg_neg]

end GoodPrime

/-- Lemma 6.1. The same four assertions are equivalent at each
sufficiently large prime, with no intersectivity assumption. -/
theorem good_prime_characterization {h : ℤ[X]} (hn : h ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], List.TFAE
      [SeriesSymmetricAt h p, GoodPrime.LeadingPair h p IsUnit,
       GoodPrime.ResidueTriple h p, ∃ x ∈ firstDigits h p, -x ∈ firstDigits h p] := by
  filter_upwards [good_reduction hn, eventually_gt_atTop h.natDegree] with p hg hp
  intro hpr
  have hred : GoodReduction h p := hg
  tfae_have 1 ↔ 2 := GoodPrime.unit_pair_iff hred
  tfae_have 3 ↔ 4 := GoodPrime.triple_iff_digits hred
  tfae_have 1 ↔ 4 := seriesSymmetricAt_iff.trans
    (symmetry_iff_opposite hred (coset_description hred) hp)
  tfae_finish

end Intersective
