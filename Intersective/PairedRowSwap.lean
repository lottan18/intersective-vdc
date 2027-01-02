import Intersective.PairedRowCount
import Intersective.WeightedProgressionsRows

/-!
# Section 7. The two CRT rows

Reversing any set of columns is an involution of the index set. We
reverse every column to form the second row of the chosen pair.
-/
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate
namespace Intersective.Paired

variable {h : ℤ[X]} {F : Family} {B : Finset ℕ} {X₀ k v : ℕ}

/-- The CRT row as the intersection of the selected residue classes. -/
theorem row_intersection (g : Growth k F) (i : RowChoice F v) (n : ℕ) :
    n ≡ rowResidue i [MOD step i] ↔
    ∀ p : v.primeFactors, n ≡ (F p.val (v.factorization p.val)).r (i p)
      [MOD p.val ^ (F p.val (v.factorization p.val)).f (i p)] := by
  have hr := (rowClasses F v).intersection i n
  rw [rowClasses_residue g i,rowClasses_step (F := F) (v := v) i] at hr
  exact hr

namespace RowPairs
variable (R : RowPairs h F B X₀)

local instance (p : v.primeFactors) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩

def exchange (p : v.primeFactors) :
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    Exchange h B p.val (F p.val (v.factorization p.val)) :=
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  Classical.choice (R.ordered p.val _ (depth_positive p.property)).1

/-- Swap the two entries in the columns indexed by S. -/
def switch (S : Finset ℕ) (i : RowChoice F v) : RowChoice F v :=
  fun p => if p.val ∈ S then (R.exchange p).flip (i p) else i p

theorem switch_involutive (S : Finset ℕ) :
    Function.Involutive (R.switch (v := v) S) := by
  intro i
  funext p
  by_cases hp : p.val ∈ S
  · simpa only [switch,hp,ite_true] using (R.exchange p).twice (i p)
  · simp [switch,hp]

/-- The second row of the ordered pair. -/
def other (i : RowChoice F v) : RowChoice F v :=
  fun p => (R.exchange p).flip (i p)

theorem other_eq_switch (i : RowChoice F v) :
    R.other i = R.switch v.primeFactors i := by
  funext p
  simp [other,switch,p.property]

theorem other_involutive : Function.Involutive (R.other (v := v)) := by
  intro i
  funext p
  exact (R.exchange p).twice (i p)

theorem other_bad (i : RowChoice F v) (p : v.primeFactors) (hb : p.val ∈ B) :
    R.other i p = i p :=
  (R.exchange p).fixed hb _

theorem dvd_steps (g : Growth k F) (hv : 0 < v) (i : RowChoice F v) :
    v ∣ step i ∧ v ∣ step (R.other i) :=
  ⟨dvd_step g hv _,dvd_step g hv _⟩

theorem step_bounds (g : Growth k F) :
    ∃ M : ℕ, 0 < M ∧ ∀ {v : ℕ}, 0 < v → ∀ i : RowChoice F v,
      step i ≤ M * v^k ∧ step (R.other i) ≤ M * v^k := by
  obtain ⟨M,hM,hu⟩ := step_bound g
  exact ⟨M,hM,fun {_} hv _ => ⟨hu hv _,hu hv _⟩⟩

/-- Conjugacy (7.1) and (8.1) for a reduced numerator represented by a natural number. -/
theorem conjugate_nat (g : Growth k F) (i : RowChoice F v) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ v.primeFactors) (hb : p ∉ B) {a m : ℕ} (hm : 0 < m)
    (ha : a.Coprime (p^m)) :
    quasiT h (rowResidue i) (step i) a (p^m) =
      conj (quasiT h (rowResidue (R.other i)) (step (R.other i)) a (p^m)) := by
  rw [local_T g,local_T g]
  simp only [center,exponent,entry,dite_eq_left hp,other]
  exact (R.exchange (v := v) ⟨p,hp⟩).conjugate hb _ a m hm ha

/-- Conjugacy (7.1) and (8.1) on the two global progressions for any integer numerator. -/
theorem conjugate (g : Growth k F) (hv : 0 < v) (i : RowChoice F v)
    {p : ℕ} [hp : Fact p.Prime] (hd : p ∣ v) (hb : p ∉ B)
    {a : ℤ} {m : ℕ} (hm : 0 < m) (ha : a.natAbs.Coprime (p^m)) :
    quasiT h (rowResidue i) (step i) a (p^m) =
      conj (quasiT h (rowResidue (R.other i)) (step (R.other i)) a (p^m)) := by
  have ha' : (a : ZMod (p^m)).val.Coprime (p^m) := by
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr ha
    rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with he|he
    · rw [he,Int.cast_natCast]; exact hu
    · rw [he,Int.cast_neg,Int.cast_natCast]; exact hu.neg
  simpa only [quasiT, Int.cast_natCast, ZMod.natCast_zmod_val] using
    R.conjugate_nat g i (Nat.mem_primeFactors.mpr ⟨hp.out,hd,hv.ne'⟩) hb hm ha'

end RowPairs
end Intersective.Paired
