import Intersective.PairedRowSwap

/-!
# Section 7. The two displayed averages

The second row runs through precisely the same multiset of progressions
as the first. This identifies both formulas with the sums of Section 5.
-/
noncomputable section
open Finset Polynomial
namespace Intersective.Paired.RowPairs

variable {h : ℤ[X]} {F : Family} {B : Finset ℕ} {X₀ v : ℕ}
variable (R : RowPairs h F B X₀)

theorem avg_other (f : RowChoice F v → ℂ) :
    avg (fun i => f (R.other i)) = avg f := by
  have hs := Equiv.sum_comp (Function.Involutive.toPerm _ R.other_involutive) f
  exact congrArg (fun z : ℂ => z / Fintype.card (RowChoice F v)) hs

theorem avg_both (f : RowChoice F v → ℂ) :
    avg f = avg (fun i => f i / 2 + f (R.other i) / 2) := by
  have hs : (∑ i : RowChoice F v, f (R.other i)) = ∑ i, f i :=
    Equiv.sum_comp (Function.Involutive.toPerm _ R.other_involutive) f
  rw [avg,avg,sum_add_distrib,← sum_div,← sum_div,hs]
  ring

/-- The average over both entries of each pair, with the corresponding
common difference in front of each inner exponential sum. -/
theorem BH_eq_pairs (n₀ : ℕ) (V : ℝ) (w : ℕ → ℝ) (X H θ : ℝ) :
    SectionFive.BH h (rows F) n₀ V w X H θ =
      ∑ v ∈ Icc 1 ⌊V⌋₊, (w v : ℂ) * avg (fun i : RowChoice F v =>
        let i' := R.other i
        (step i : ℂ) / 2 * (∑ n ∈ Icc n₀ ⌊X⌋₊ with n % step i = rowResidue i,
          (quasiSmooth h.natDegree H n : ℂ) * quasiPhase (θ * ((h.eval (n : ℤ) : ℤ) : ℝ))) +
        (step i' : ℂ) / 2 * (∑ n ∈ Icc n₀ ⌊X⌋₊ with n % step i' = rowResidue i',
          (quasiSmooth h.natDegree H n : ℂ) * quasiPhase (θ * ((h.eval (n : ℤ) : ℤ) : ℝ)))) := by
  refine sum_congr rfl fun v _ => congrArg ((w v:ℂ) * ·) ?_
  refine (R.avg_both (fun i : RowChoice F v =>
    quasiSum h (rowResidue i) (step i) n₀ ⌊X⌋₊ H θ)).trans ?_
  refine congrArg avg (funext fun i => ?_)
  dsimp only [quasiSum]
  ring

/-- The complete sum Tᵥ(a,q) before the average over v. -/
theorem T_eq_pairs (v : ℕ) (a : ℤ) (q : ℕ) [NeZero q] :
    T h F v a q = avg (fun i : RowChoice F v =>
      let i' := R.other i
      (1/2 : ℂ) * (∑ x : ZMod q, ZMod.stdAddChar
        ((a : ZMod q) * aeval ((rowResidue i : ZMod q) + step i*x) h)) +
      (1/2 : ℂ) * (∑ x : ZMod q, ZMod.stdAddChar
        ((a : ZMod q) * aeval ((rowResidue i' : ZMod q) + step i'*x) h))) := by
  rw [T_eq]
  refine (R.avg_both _).trans ?_
  refine congrArg avg (funext fun i => ?_)
  dsimp only [quasiT]
  ring

/-- The resulting complete sum C(a,q) with arbitrary outer weights. -/
theorem C_eq_pairs (V : ℕ) (w : ℕ → ℝ) (a : ℤ) (q : ℕ) [NeZero q] :
    SectionFive.globalC h (rows F) V w a q =
      ∑ v ∈ Icc 1 V, (w v : ℂ) * avg (fun i : RowChoice F v =>
        quasiT h (rowResidue i) (step i) a q / 2 +
        quasiT h (rowResidue (R.other i)) (step (R.other i)) a q / 2) := by
  refine sum_congr rfl fun v _ => congrArg ((w v:ℂ) * ·) ?_
  rw [rows_T,T_eq]
  exact R.avg_both _

end Intersective.Paired.RowPairs
