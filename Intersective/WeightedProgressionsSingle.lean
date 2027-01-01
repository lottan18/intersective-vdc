import Intersective.WeightedProgressionsCharacter
import Intersective.QuasiCRTResidue
import Intersective.QuasiShift

/-!
# Sections 4 and 6. Lemma 5.4 for a single progression

At p dividing v take the sole residue r modulo the exact power of p
in v, with weight one. For the residue used in Section 6 this is
precisely the reduction of the chosen p-adic root. For squares and
cubes it is zero.
-/
noncomputable section
open Finset Polynomial
namespace Intersective
namespace WeightedProgressions

def single (v r : ℕ) : Classes ↥v.primeFactors where
  p i := i.val
  prime i := Nat.prime_of_mem_primeFactors i.property
  distinct := Subtype.val_injective
  A _ := Unit
  finite _ := inferInstance
  k i _ := v.factorization i.val
  r _ _ := r
  w _ _ := 1
  nonneg _ _ := zero_le_one
  total _ := by simp

variable {v r : ℕ}

theorem single_step (hv : 0 < v) (x : (single v r).Choice) : (single v r).step x = v := by
  change (∏ i : ↥v.primeFactors, i.val ^ v.factorization i.val) = v
  rw [prod_coe_sort v.primeFactors (fun p => p ^ v.factorization p)]
  exact Nat.prod_factorization_pow_eq_self hv.ne'

theorem single_residue (hr : r < v) (x : (single v r).Choice) :
    (single v r).residue x = r := by
  have hv : 0 < v := Nat.zero_le r |>.trans_lt hr
  have h := (single v r).intersection x r
  rw [single_step hv x] at h
  have hlt := (single v r).residue_lt x
  rw [single_step hv x] at hlt
  exact ((h.mpr (fun _ => Nat.ModEq.refl _)).eq_of_lt_of_lt hr hlt).symm

theorem single_average (hr : r < v) (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    (single v r).average ((single v r).factor f) =
      ∑ y : ZMod q, f (r + v*y) := by
  refine Eq.trans ?_ ((single v r).average_const _)
  refine congrArg (single v r).average (funext fun x => ?_)
  rw [Classes.factor,single_step (Nat.lt_of_le_of_lt (Nat.zero_le r) hr),single_residue hr]

/-- The second assertion of Lemma 5.4 discards all primes other than p. -/
theorem single_primary (hr : r < v) (p : ℕ) [hp : Fact p.Prime] (m : ℕ)
    (f : ZMod (p^m) → ℂ) :
    (∑ y : ZMod (p^m), f (r+v*y)) =
      ∑ y : ZMod (p^m), f (r+(p ^ v.factorization p:ℕ)*y) := by
  let D := single v r
  rw [← single_average hr _ f]
  by_cases hd : p ∈ v.primeFactors
  · let i : ↥v.primeFactors := ⟨p,hd⟩
    have : NeZero (D.p i ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    refine (D.average_primary i m f).trans ?_
    change (∑ _ : Unit, ((1:ℝ):ℂ) * ∑ y : ZMod (p^m), f (r+(p ^ v.factorization p:ℕ)*y)) = _
    simp
  · have hc (i : ↥v.primeFactors) : ¬ D.p i ∣ p^m := by
      intro h
      have he := (hp.out.dvd_iff_eq (D.prime i).ne_one).mp ((D.prime i).dvd_of_dvd_pow h)
      exact hd (he.symm ▸ i.property)
    have he : v.factorization p = 0 := Finsupp.notMem_support_iff.mp hd
    rw [D.average_free hc,he,pow_zero,Nat.cast_one]
    simp only [one_mul]
    exact (Equiv.sum_comp (Equiv.addLeft _) f).symm

end WeightedProgressions
open WeightedProgressions

/-- Equation (5.11) for the single progressions of Sections 4 and 6. -/
theorem quasiT_single_factorization (h : ℤ[X]) (hi : Counting.IsIntersective h)
    {a : ℤ} {q : ℕ} [NeZero q] (hcop : a.natAbs.Coprime q) :
    ∃ A : q.primeFactors → ℕ,
      (∀ i, (A i).Coprime (i.val ^ q.factorization i.val)) ∧
      ∀ v : ℕ, 0 < v → quasiT h (quasiResidue h hi v) v a q =
        ∏ i : q.primeFactors,
          letI : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
          quasiT h (quasiResidue h hi v) v (A i) (i.val ^ q.factorization i.val) := by
  obtain ⟨A,hA,hf⟩ := polynomial_product h hcop
  refine ⟨A,hA,fun v hv => ?_⟩
  have hr := quasiResidue_lt h hi hv
  refine (single_average hr q (polynomialPhase h a q)).symm.trans
    ((hf (single v (quasiResidue h hi v))).trans ?_)
  refine prod_congr rfl fun i _ => ?_
  let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  exact single_average hr _ (polynomialPhase h (A i) _)

/-- Formula (5.7) at the chosen p-adic root. Only the representative of
the center remains to be translated after Lemma 5.4. -/
theorem quasiT_single_local (h : ℤ[X]) (hi : Counting.IsIntersective h)
    {p : ℕ} [Fact p.Prime] (a m : ℕ) {v : ℕ} (hv : 0 < v) :
    quasiT h (quasiResidue h hi v) v a (p^m) =
      completeSum (progression h (quasiRoot h hi p) ((p : ℤ_[p])^(v.factorization p))) a m := by
  refine (single_primary (quasiResidue_lt h hi hv) p m (polynomialPhase h a (p^m))).trans ?_
  rw [← translate_progression h (quasiResidue h hi v) _ 1 _ _ _ isUnit_one
    (quasiResidue_padic h hi hv p),mul_one]
  unfold completeSum polynomialPhase
  refine sum_congr rfl fun x _ => ?_
  simp only [progression_eval,map_natCast,map_pow,Nat.cast_pow,Int.cast_natCast]

end Intersective
