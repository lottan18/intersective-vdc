import Intersective.ReductionFactors
import Intersective.ReductionLocal

/-! ## Appendix F. Good reduction outside a finite set of primes -/
open Polynomial Filter
namespace Intersective

/-- A nonzero constant reduces to a unit at all sufficiently large primes.
In this case neither ring has a root. -/
theorem good_reduction_constant {d : ℤ} (hd : d ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], GoodReduction (C d) p := by
  filter_upwards [eventually_int_nonzero hd] with p hp
  intro i
  constructor
  · intro x hx
    exact (hp (by simpa using hx)).elim
  · intro z hz
    exact ((Int.cast_ne_zero.mpr hd : (d : ℤ_[p]) ≠ 0) (by simpa using hz)).elim

/-- Separability of a rational irreducible polynomial rules out repeated
residue roots outside a finite set. -/
theorem good_reduction_irreducible {g : ℤ[X]}
    (hg : Irreducible (g.map (Int.castRingHom ℚ))) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], GoodReduction g p := by
  have hd := hg.natDegree_pos
  rw [natDegree_map_eq_of_injective (by exact Int.cast_injective)] at hd
  have hc : IsCoprime (g.map (Int.castRingHom ℚ)) (g.derivative.map (Int.castRingHom ℚ)) := by
    rw [← derivative_map]
    exact hg.separable
  filter_upwards [eventually_no_common_root hc] with p hp
  intro i
  exact goodReduction_of_simple hd hp

/-- For all sufficiently large primes p every root of h modulo p lifts
to a root in ℤ_p, and the first nonzero Taylor coefficient at every
integral p-adic root is a unit. Multiplicities are allowed. -/
theorem good_reduction {h : ℤ[X]} (hn : h ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], GoodReduction h p := by
  induction hd : h.natDegree using Nat.strong_induction_on generalizing h with
  | ind n ih =>
    by_cases hz : h.natDegree = 0
    · obtain ⟨d,rfl⟩ := natDegree_eq_zero.mp hz
      exact good_reduction_constant (by intro he; simp [he] at hn)
    obtain ⟨g,u,r,hr,he,hu,hg,hcop⟩ := split_primitive_factor (Nat.pos_of_ne_zero hz)
    have hnu : u ≠ 0 := right_ne_zero_of_mul (show g^r*u ≠ 0 by rwa [← he])
    have hrec := ih u.natDegree (by omega) hnu rfl
    filter_upwards [good_reduction_irreducible hg, hrec,
      eventually_no_common_root hcop] with p hp hpu hsep
    intro i
    rw [he]
    apply (GoodReduction.pow hp hr).mul hpu
    intro x hx
    rw [map_pow, pow_eq_zero_iff hr.ne'] at hx
    exact hsep x hx

end Intersective
