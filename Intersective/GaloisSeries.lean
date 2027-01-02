import Intersective.GaloisReduction
import Intersective.SeriesConverse

/-! # Detecting symmetry in the power series notation of the introduction -/
noncomputable section
open Filter Polynomial
namespace Intersective.Galois

def SeriesBad (h : ℤ[X]) (p : ℕ) : Prop :=
  ∃ hp : Fact p.Prime, ¬ @SeriesSymmetricAt h p hp

theorem series_bad_eq (h : ℤ[X]) : SeriesBad h = IsBad h := by
  funext p
  apply propext
  exact exists_congr fun hp => not_congr (@seriesSymmetricAt_iff p hp h)

theorem series_detection {h : ℤ[X]} (hn : h ≠ 0) :
    ∃ f : ℤ[X], f.Monic ∧ (f.map (algebraMap ℤ ℚ)).Separable ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], SeriesSymmetricAt h p ↔ HasRootMod f p := by
  obtain ⟨f,hf,hsep,hgood⟩ := detection hn
  refine ⟨f,hf,hsep,?_⟩
  filter_upwards [hgood] with p hp
  intro i
  exact seriesSymmetricAt_iff.trans hp

/-- A root and its first nonzero Taylor coefficient in characteristic zero. -/
theorem exists_order {h : ℤ[X]} (hn : h ≠ 0) {K : Type} [Field K] [CharZero K]
    {z : K} (hz : aeval z h = 0) : ∃ r ∈ Finset.Icc 1 h.natDegree, Root h r z := by
  classical
  have htop : aeval z (hasseDeriv h.natDegree h) ≠ 0 := by
    rw [hasseDeriv_natDegree_eq_C,aeval_C,algebraMap_int_eq]
    exact Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)
  have hex : ∃ r : ℕ, aeval z (hasseDeriv r h) ≠ 0 := ⟨_,htop⟩
  have hpos : 0 < Nat.find hex := by
    apply Nat.pos_of_ne_zero
    intro he
    have hh := Nat.find_spec hex
    rw [he,hasseDeriv_zero,LinearMap.id_apply,hz] at hh
    exact hh rfl
  exact ⟨_,Finset.mem_Icc.mpr ⟨hpos,Nat.find_min' hex htop⟩,
    fun _ hi => not_not.mp (Nat.find_min hex hi),Nat.find_spec hex⟩

/-- In the algebraic closure we can use the same root twice. This also
shows that the family of fields used to define f is nonempty. -/
theorem solvable_closure {h : ℤ[X]} (hk : 0 < h.natDegree) : Solvable h Closure := by
  have hn : h ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero Closure h (natDegree_pos_iff_degree_pos.mp hk).ne'
  obtain ⟨r,hr,hu⟩ := exists_order hn hz
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(aeval z (hasseDeriv r h)) /
    aeval z (hasseDeriv r h)) (show 0 < r from (Finset.mem_Icc.mp hr).1)
  exact ⟨r,hr,r,hr,z,z,t,hu,hu,by rw [Nat.gcd_self]; exact ht⟩

/-- The polynomial detecting symmetry is nonconstant, monic, and has
distinct complex roots. The equivalent conditions use the series in (1.2). -/
theorem series_detector_exists {h : ℤ[X]} (hk : 0 < h.natDegree) :
    ∃ f : ℤ[X], 0 < f.natDegree ∧ f.Monic ∧ (f.aroots ℂ).Nodup ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], SeriesSymmetricAt h p ↔ HasRootMod f p := by
  have hn : h ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨f,hf,hsep,he⟩ := polynomial_exists h
  have hdeg : 0 < f.natDegree := by
    obtain ⟨x,hx⟩ := (he Closure).mp (solvable_closure hk)
    by_contra! hdeg
    have hlead := hf.leadingCoeff
    rw [leadingCoeff,Nat.eq_zero_of_le_zero hdeg] at hlead
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg),hlead,map_one,map_one] at hx
    exact one_ne_zero hx
  refine ⟨f,hdeg,hf,?_,?_⟩
  · rw [aroots_def,IsScalarTower.algebraMap_eq ℤ ℚ ℂ,← Polynomial.map_map]
    exact nodup_roots hsep.map
  · filter_upwards [solvable_iff hn,good_reduction hf.ne_zero] with p hsym hg
    intro hp
    exact seriesSymmetricAt_iff.trans (hsym.symm.trans ((he ℚ_[p]).trans (padic_iff_mod hf hg)))

end Intersective.Galois
