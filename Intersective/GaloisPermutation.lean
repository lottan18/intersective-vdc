import Intersective.GaloisReduction
import Intersective.GaloisPrimeCount
import Intersective.Lifting
import TauCeti.GroupTheory.Perm.Partition

/-! # The polynomial proof of Lemma 10.3. A permutation with no fixed points

Infinitely many bad primes allow us to avoid the finitely many primes
excluded by `detection` as well as those dividing the discriminant.
-/
noncomputable section
open Filter Finset Polynomial
namespace Intersective.Galois

/-- Choose a bad prime at which both the polynomial description and the
discriminant restriction for Dedekind's theorem hold. -/
theorem exists_prime_no_root {h f : ℤ[X]} (hs : ¬Symmetry h)
    (he : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], SymmetricAt h p ↔ HasRootMod f p)
    {D : ℤ} (hD : D ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ¬ (p:ℤ) ∣ D ∧ ¬ HasRootMod f p := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp he
  obtain ⟨p,⟨hp,hbad⟩,hp'⟩ := (infinite_bad_primes hs).exists_gt (max n₀ D.natAbs)
  have hlarge := (le_max_right _ _).trans_lt hp'
  refine ⟨p,hp.out,?_,fun hr => hbad ((h₀ p ((le_max_left _ _).trans hp'.le)).mpr hr)⟩
  intro hd
  have hd' : p ∣ D.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact hlarge.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hd')

theorem fixed_point_iff_one {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    (∃ x, π x = x) ↔ 1 ∈ π.fullCycleType := by
  rw [← Multiset.count_pos,Equiv.Perm.count_one_fullCycleType_eq_card_filter,
    Finset.card_pos,Finset.filter_nonempty_iff]
  simp

/-- The density of the complement is the proportion of group elements
with no fixed root. One such element already gives the lower bound 1/|G|. -/
theorem complement_proportion {G : Type*} [Finite G] {P : G → Prop} {σ : G} (hσ : ¬ P σ) :
    let d := (Nat.card {τ : G // ¬ P τ} : ℝ) / Nat.card G
    d = 1 - (Nat.card {τ : G // P τ} : ℝ) / Nat.card G ∧
      0 < 1 / (Nat.card G : ℝ) ∧ 1 / (Nat.card G : ℝ) ≤ d := by
  classical
  let := Fintype.ofFinite G
  let : Nonempty G := ⟨σ⟩
  let : Nonempty {τ : G // ¬ P τ} := ⟨⟨σ,hσ⟩⟩
  have hG : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have h1 : (1:ℝ) ≤ Nat.card {τ : G // ¬ P τ} := by
    exact_mod_cast (show 1 ≤ Nat.card {τ : G // ¬ P τ} from Nat.card_pos)
  refine ⟨?_,by positivity,div_le_div_of_nonneg_right h1 hG.le⟩
  have hcard : Nat.card {τ : G // ¬ P τ} = Nat.card G - Nat.card {τ : G // P τ} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  rw [hcard,Nat.cast_sub (Finite.card_subtype_le P),sub_div,div_self hG.ne']

end Intersective.Galois
