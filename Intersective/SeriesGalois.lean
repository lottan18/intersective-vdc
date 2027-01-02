import Intersective.GaloisDefs
import Intersective.GoodReduction
import Intersective.SeriesExpansion
import Intersective.Opposite
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# From the leading terms to the p-adic analogue of (6.1)

For p outside the finite set of primes of bad reduction and those dividing
the leading coefficient, all rational p-adic roots are integral and their
first nonzero Taylor coefficients are units. For a fixed pair of such roots,
the two scalings can be replaced by one solution of the gcd equation.
-/

noncomputable section
open Polynomial Filter Finset
namespace Intersective.Galois

variable {h : ℤ[X]} {p : ℕ} [Fact p.Prime] {r s : ℕ}

lemma Root.unique {K : Type} [Field K] {z : K} (hr : Root h r z) (hs : Root h s z) :
    r = s := by
  rcases lt_trichotomy r s with he|he|he
  · exact (hr.2 (hs.1 r he)).elim
  · exact he
  · exact (hs.2 (hr.1 s he)).elim

/-- A root belongs to ℤₚ if the leading coefficient is a p-adic unit. -/
lemma integral_root (hl : IsUnit (h.leadingCoeff : ℤ_[p])) {z : ℚ_[p]}
    (hz : aeval z h = 0) : ∃ x : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] x = z := by
  let P := h.map (algebraMap ℤ ℤ_[p])
  have hu : IsUnit P.leadingCoeff := by
    dsimp only [P]
    rw [leadingCoeff_map_of_injective (by exact Int.cast_injective)]
    exact hl
  have hp : aeval z P = 0 := (aeval_map_algebraMap ℤ_[p] z h).trans hz
  have hi := (isIntegral_leadingCoeff_smul P z hp).smul ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  apply IsIntegrallyClosed.isIntegral_iff.mp
  simpa [smul_smul] using hi

/-- Express the two sides of the Taylor coefficient identity in ℚₚ. -/
lemma root_of_expansion {x a : ℤ_[p]} {P : ℤ_[p][X]} (ha : IsUnit a)
    (hP : aeval (C x + X) h = X^r * (C a + X * P)) :
    let φ := algebraMap ℤ_[p] ℚ_[p]
    Root h r (φ x) ∧ aeval (φ x) (hasseDeriv r h) = φ a := by
  intro φ
  have coeff (i : ℕ) : aeval (φ x) (hasseDeriv i h) =
      φ ((X^r * (C a + X * P)).coeff i) := by
    rw [← hP, translated_coeff, SeriesExpansion.aeval_hom]
  have hr : aeval (φ x) (hasseDeriv r h) = φ a := by
    rw [coeff, coeff_X_pow_mul']
    simp
  refine ⟨⟨fun i hi => ?_,?_⟩,hr⟩
  · rw [coeff, coeff_X_pow_mul', ite_eq_right hi.not_ge, map_zero]
  · rw [hr]
    exact (ha.map φ).ne_zero

/-- Recover the normalized expansion at the prescribed root and order. -/
lemma expansion_of_root (hl : IsUnit (h.leadingCoeff : ℤ_[p])) (hg : GoodReduction h p)
    {z : ℚ_[p]} (hr : 0 < r) (hz : Root h r z) :
    ∃ (x a : ℤ_[p]) (P : ℤ_[p][X]), IsUnit a ∧
      aeval (C x + X) h = X^r * (C a + X * P) ∧
      aeval z (hasseDeriv r h) = algebraMap ℤ_[p] ℚ_[p] a := by
  have hz0 : aeval z h = 0 := by simpa using hz.1 0 hr
  obtain ⟨x,rfl⟩ := integral_root hl hz0
  rw [SeriesExpansion.aeval_hom,map_eq_zero_iff _ (IsFractionRing.injective _ _)] at hz0
  obtain ⟨k,a,P,_,_,ha,hP⟩ := hg.expand x hz0
  obtain ⟨hk,he⟩ := root_of_expansion ha hP
  obtain rfl := hk.unique hz
  exact ⟨x,a,P,ha,hP,he⟩

/-- The ratio v^(s/d)/u^(r/d) supplies a solution for the gcd d. -/
lemma gcd_solution {K : Type} [Field K] {a b u v : K}
    (hb : b ≠ 0) (hu : u ≠ 0) (he : a * u^r = -(b * v^s)) :
    ∃ t : K, t ^ Nat.gcd r s = -a / b := by
  let d := Nat.gcd r s
  refine ⟨v^(s/d) / u^(r/d),?_⟩
  rw [div_pow, ← pow_mul, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_right r s),
    Nat.div_mul_cancel (Nat.gcd_dvd_left r s), div_eq_div_iff (pow_ne_zero _ hu) hb,
    neg_mul,he,neg_neg,mul_comm]

/-- The p-adic gcd equation forces t to be a unit. -/
lemma gcd_unit {a b : ℤ_[p]} (ha : IsUnit a) (hb : IsUnit b) (hr : 0 < r)
    {t : ℚ_[p]} (ht : t ^ Nat.gcd r s =
      -(algebraMap ℤ_[p] ℚ_[p] a) / algebraMap ℤ_[p] ℚ_[p] b) :
    ∃ T : ℤ_[p]ˣ, (T : ℤ_[p]) ^ Nat.gcd r s * b = -a := by
  let φ := algebraMap ℤ_[p] ℚ_[p]
  have ht1 : ‖t‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg t) zero_le_one (Nat.gcd_pos_of_pos_left s hr).ne').mp
    rw [one_pow, ← norm_pow, ht, norm_div, norm_neg]
    change ‖(a : ℚ_[p])‖ / ‖(b : ℚ_[p])‖ = 1
    rw [PadicInt.norm_coe, PadicInt.norm_coe, PadicInt.isUnit_iff.mp ha,
      PadicInt.isUnit_iff.mp hb, one_div, inv_one]
  let x : ℤ_[p] := ⟨t,ht1.le⟩
  have hx : IsUnit x := PadicInt.isUnit_iff.mpr ht1
  refine ⟨hx.unit,?_⟩
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [map_mul,map_pow,map_neg]
  exact (eq_div_iff (hb.map φ).ne_zero).mp ht

/-- Bézout's identity gives the two unit scalings u and v. -/
lemma gcd_scalings {a b : ℤ_[p]} {T : ℤ_[p]ˣ} (he : (T : ℤ_[p]) ^ Nat.gcd r s * b = -a) :
    ∃ u v : ℤ_[p], IsUnit u ∧ IsUnit v ∧ a * u^r = -(b * v^s) := by
  let U := T ^ (-Nat.gcdA r s)
  let V := T ^ Nat.gcdB r s
  have hid : T ^ Nat.gcd r s * U^r = V^s := by
    dsimp only [U,V]
    rw [← zpow_natCast, ← zpow_natCast (T ^ _), ← zpow_natCast (T ^ _),
      ← zpow_mul, ← zpow_mul, ← zpow_add, Nat.gcd_eq_gcd_ab,
      show (r : ℤ) * Nat.gcdA r s + (s : ℤ) * Nat.gcdB r s + -Nat.gcdA r s * r =
        Nat.gcdB r s * s by ring]
  have hid' := congrArg (fun x : ℤ_[p]ˣ => (x : ℤ_[p])) hid
  simp only [Units.val_mul,Units.val_pow_eq_pow_val] at hid'
  refine ⟨U,V,U.isUnit,V.isUnit,?_⟩
  rw [← hid', ← mul_assoc, mul_comm b, he, neg_mul, neg_neg]

/-- The direction from the leading Taylor terms to the p-adic gcd equation. -/
theorem solvable_of_symmetric (hg : GoodReduction h p) (hs : SymmetricAt h p) :
    Solvable h ℚ_[p] := by
  obtain ⟨x,y,a,b,u,v,r,s,hr,hs,P,Q,ha,hb,hu,hv,hP,hQ,ho⟩ := hs.unit_pair hg
  let φ := algebraMap ℤ_[p] ℚ_[p]
  obtain ⟨hx,hx'⟩ := root_of_expansion ha hP
  obtain ⟨hy,hy'⟩ := root_of_expansion hb hQ
  have he := congrArg φ ho
  rw [map_mul,map_pow,map_neg,map_mul,map_pow] at he
  obtain ⟨t,ht⟩ := gcd_solution (hb.map φ).ne_zero (hu.map φ).ne_zero he
  exact ⟨r,hr,s,hs,φ x,φ y,t,hx,hy,by rw [hx',hy']; exact ht⟩

/-- The converse uses integrality at both roots and the same pair, even if
the two roots coincide. -/
theorem symmetric_of_solvable (hl : IsUnit (h.leadingCoeff : ℤ_[p]))
    (hg : GoodReduction h p) (hs : Solvable h ℚ_[p]) : SymmetricAt h p := by
  obtain ⟨r,hr,s,hs,z,w,t,hz,hw,ht⟩ := hs
  have hr' : 0 < r := (mem_Icc.mp hr).1
  have hs' : 0 < s := (mem_Icc.mp hs).1
  obtain ⟨x,a,P,ha,hP,hA⟩ := expansion_of_root hl hg hr' hz
  obtain ⟨y,b,Q,hb,hQ,hB⟩ := expansion_of_root hl hg hs' hw
  rw [hA,hB] at ht
  obtain ⟨T,hT⟩ := gcd_unit ha hb hr' ht
  obtain ⟨u,v,hu,hv,ho⟩ := gcd_scalings hT
  obtain ⟨L,hL⟩ := scale_expansion hP u
  obtain ⟨M,hM⟩ := scale_expansion hQ v
  refine ⟨x,y,u,v,a*u^r,hu.ne_zero,hv.ne_zero,(ha.mul (hu.pow r)).ne_zero,
    r,s,hr',hs',L,M,hL,?_⟩
  rw [hM,ho,map_neg,neg_mul,neg_neg]

/-- The equivalence of the leading-term and gcd conditions outside finitely many primes. -/
theorem solvable_iff (hn : h ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Solvable h ℚ_[p] ↔ SymmetricAt h p := by
  filter_upwards [good_reduction hn,eventually_int_nonzero (leadingCoeff_ne_zero.mpr hn)] with p hg hp
  intro i
  have hl : IsUnit (h.leadingCoeff : ℤ_[p]) := by
    rw [← residue_ne_zero_iff_unit,map_intCast]
    exact hp
  exact ⟨symmetric_of_solvable hl hg,solvable_of_symmetric hg⟩

end Intersective.Galois
