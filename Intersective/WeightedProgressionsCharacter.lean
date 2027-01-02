import Intersective.WeightedProgressionsCoordinate
import Intersective.QuasiCRTCharacter

/-!
# Section 4. Applying Lemma 4.4 to polynomial phases

A single choice of the numerators in (4.10) gives (4.11) for every
independent system of progressions. This includes the one-class
construction and the averages over pairs.
-/
noncomputable section
open Finset Polynomial
namespace Intersective.WeightedProgressions

/-- Version in which the product of the periods is named q. -/
theorem factor_product {J : Type} [Fintype J] {Q : J → ℕ} [∀ j, NeZero (Q j)]
    {q : ℕ} [NeZero q] (he : q = ∏ j, Q j)
    (hc : Pairwise (fun i j => (Q i).Coprime (Q j)))
    (f : ZMod q → ℂ) (g : ∀ j, ZMod (Q j) → ℂ)
    (hfg : ∀ n : ℕ, f n = ∏ j, g j n)
    {ι : Type} [Fintype ι] [DecidableEq ι] (D : Classes ι) :
    D.average (D.factor f) = ∏ j, D.average (D.factor (g j)) := by
  subst q
  have h (x : D.Choice) : D.factor f x = productSum Q g (D.residue x) (D.step x) := by
    unfold Classes.factor productSum
    refine sum_congr rfl fun y _ => ?_
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] using
      hfg (D.residue x + D.step x*y.val)
  exact (congrArg D.average (funext h)).trans (D.multiplicative hc g)

def polynomialPhase (h : ℤ[X]) (a : ℤ) (q : ℕ) [NeZero q] (x : ZMod q) : ℂ :=
  ZMod.stdAddChar ((a:ZMod q) * aeval x h)

/-- The choice of A is independent of the local weights, classes and
the set of primes used to construct the progression. -/
theorem polynomial_product (h : ℤ[X]) {a : ℤ} {q : ℕ} [NeZero q]
    (hcop : a.natAbs.Coprime q) :
    ∃ A : q.primeFactors → ℕ,
      (∀ i, (A i).Coprime (i.val ^ q.factorization i.val)) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (D : Classes ι),
        D.average (D.factor (polynomialPhase h a q)) =
          ∏ i : ↥q.primeFactors,
            letI : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
            D.average (D.factor (polynomialPhase h (A i) (i.val ^ q.factorization i.val))) := by
  let Q (i : ↥q.primeFactors) := i.val ^ q.factorization i.val
  let : ∀ i, NeZero (Q i) := fun i =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors i.property).ne_zero⟩
  let φ := ZMod.equivPi q (NeZero.ne q)
  obtain ⟨A,hA,hφ⟩ := crtCharacter Q φ a hcop
  refine ⟨A,hA,fun {_} [_] [_] D => ?_⟩
  have he : q = ∏ i, Q i :=
    (Nat.prod_factorization_pow_eq_self (NeZero.ne q)).symm.trans
      (prod_coe_sort q.primeFactors (fun p => p ^ q.factorization p)).symm
  have hc : Pairwise (fun i j => (Q i).Coprime (Q j)) := fun i j hij =>
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
      (Nat.prime_of_mem_primeFactors j.property)).mpr (hij ∘ Subtype.ext)).pow _ _
  refine factor_product he hc (polynomialPhase h a q)
    (fun i => polynomialPhase h (A i) (Q i)) ?_ D
  intro n
  rw [polynomialPhase,hφ]
  refine prod_congr rfl fun i _ => ?_
  let π := (Pi.evalRingHom (fun j => ZMod (Q j)) i).comp φ.toRingHom
  have hx : π (aeval (n:ZMod q) h) = aeval (n:ZMod (Q i)) h := by
    rw [← map_natCast π]
    exact (aeval_algHom_apply π.toIntAlgHom (n:ZMod q) h).symm
  change ZMod.stdAddChar ((A i:ZMod (Q i))*π (aeval (n:ZMod q) h)) = _
  rw [hx,polynomialPhase,Int.cast_natCast]

end Intersective.WeightedProgressions
