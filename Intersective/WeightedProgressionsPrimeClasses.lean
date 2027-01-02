import Intersective.WeightedProgressionsCoordinate
import Intersective.PrimeProgression

/-!
# Section 11. The weighted pairs as a family in Lemma 4.4

At each prime s the parameter t gives the residue 1+t. The excluded
parameters have weight zero. Both orders of every pair are included,
so the weighted average of the first progression is the average over
the two progressions in (11.1).
-/
noncomputable section
open Finset
open Intersective.WeightedProgressions
namespace Intersective.Shifted

def pairClasses (v : ℕ) : Classes ↥v.primeFactors where
  p i := i.val
  prime i := Nat.prime_of_mem_primeFactors i.property
  distinct := Subtype.val_injective
  A i := ZMod i.val
  finite i := by
    let : NeZero i.val := ⟨(Nat.prime_of_mem_primeFactors i.property).ne_zero⟩
    infer_instance
  k _ _ := 1
  r _ t := (1+t).val
  w i := w i.val
  nonneg i := w_nonneg i.val
  total i := by
    let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    exact w_sum

variable {q v : ℕ}

theorem pairClasses_step (hv : Squarefree v) (x : (pairClasses v).Choice) :
    (pairClasses v).step x = v := by
  change (∏ i : ↥v.primeFactors, i.val ^ 1) = v
  simp only [pow_one,prod_coe_sort v.primeFactors (fun p => p),Nat.prod_primeFactors_of_squarefree hv]

theorem pairClasses_weight (hv : Squarefree v) (t : ZMod v) :
    (pairClasses v).weight (crt hv t) = pairWeight v t := by
  rw [pairWeight,← prod_coe_sort]
  exact prod_congr rfl fun i _ => congrArg (w i.val) (crt_apply hv t i)

theorem pairClasses_residue [NeZero v] (hv : Squarefree v) (t : ZMod v) :
    (pairClasses v).residue (crt hv t) = (1+t).val := by
  have hlt := (pairClasses v).residue_lt (crt hv t)
  rw [pairClasses_step hv (crt hv t)] at hlt
  apply Nat.ModEq.eq_of_lt_of_lt _ hlt (ZMod.val_lt _)
  symm
  have h := (pairClasses v).intersection (crt hv t) (1+t).val
  rw [pairClasses_step hv (crt hv t)] at h
  refine h.mpr fun i => ?_
  let : NeZero i.val := ⟨(Nat.prime_of_mem_primeFactors i.property).ne_zero⟩
  change (1+t).val ≡ (1 + crt hv t i).val [MOD i.val ^ 1]
  rw [pow_one, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_val,
    crt_apply, ZMod.cast_add (Nat.mem_primeFactors.mp i.property).2.1,
    ZMod.cast_one (Nat.mem_primeFactors.mp i.property).2.1]

/-- The local function on the whole residue ring, extended by zero
outside the units. -/
def unitPhase (a : ℤ) (q : ℕ) [NeZero q] (y : ZMod q) : ℂ :=
  if IsUnit y then phase a q (y - 1) else 0

/-- The normalization φ(v)/φ(vq) from the complete sum in Section 11.
The average here is exactly the independent average of Lemma 4.4. -/
theorem T_as_average [NeZero q] (a : ℤ) (hv : Squarefree v) :
    T a q v = (v.totient:ℂ) / ((v*q).totient:ℂ) *
      (pairClasses v).average ((pairClasses v).factor (unitPhase a q)) := by
  let : NeZero v := ⟨hv.ne_zero⟩
  rw [← pairedT_eq a hv,pairedT,pairAverage_first,Classes.average,sum_div,mul_sum]
  let e : ZMod v ≃ (pairClasses v).Choice := (crt hv).toEquiv
  refine Fintype.sum_equiv e _ _ fun t => ?_
  have hw : (pairClasses v).weight (e t) = pairWeight v t := pairClasses_weight hv t
  have hr : (pairClasses v).residue (e t) = (1+t).val := pairClasses_residue hv t
  rw [hw,Classes.factor,hr,pairClasses_step hv (e t)]
  rw [sum_filter]
  simp only [unitPhase,← ZMod.isUnit_iff_coprime,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  ring

end Intersective.Shifted
