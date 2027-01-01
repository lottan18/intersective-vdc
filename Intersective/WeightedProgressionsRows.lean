import Intersective.WeightedProgressionsCharacter
import Intersective.PairedGlobal

/-!
# Equations (5.7) and (5.11) for the progression families

The average over all choices in a row is the product measure of
Lemma 5.4 with uniform local weights. In particular, the progression
through a different prime can be discarded before evaluating the sum.
-/
noncomputable section
open Finset Polynomial
open Intersective.WeightedProgressions
namespace Intersective.Paired
variable {F : Family} {v k p : ℕ}

def rowClasses (F : Family) (v : ℕ) : Classes ↥v.primeFactors where
  p i := i.val
  prime i := Nat.prime_of_mem_primeFactors i.property
  distinct := Subtype.val_injective
  A i := (F i.val (v.factorization i.val)).ι
  finite _ := inferInstance
  k i := (F i.val (v.factorization i.val)).f
  r i := (F i.val (v.factorization i.val)).r
  w i _ := (Fintype.card (F i.val (v.factorization i.val)).ι:ℝ)⁻¹
  nonneg _ _ := by positivity
  total i := by simp

theorem rowClasses_step (x : RowChoice F v) :
    (rowClasses F v).step x = step x := by
  rw [step,← prod_coe_sort]
  refine prod_congr rfl fun i _ => ?_
  simp [exponent,entry,i.property,Classes.modulus,rowClasses]

theorem rowClasses_residue (g : Growth k F) (x : RowChoice F v) :
    (rowClasses F v).residue x = rowResidue x := by
  apply Nat.ModEq.eq_of_lt_of_lt _ ((rowClasses F v).residue_lt x)
    (by rw [rowClasses_step x]; exact residue_lt x)
  symm
  refine ((rowClasses F v).intersection x (rowResidue x)).mpr fun i => ?_
  let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp (residue_mod x i.val)
  rw [step_factorization g] at h
  simpa [center,exponent,entry,i.property,Classes.modulus,rowClasses] using h

theorem rowClasses_average (f : RowChoice F v → ℂ) :
    (rowClasses F v).average f = avg f := by
  have hw (x : RowChoice F v) :
      (rowClasses F v).weight x = (Fintype.card (RowChoice F v):ℝ)⁻¹ := by
    unfold Classes.weight RowChoice
    rw [Fintype.card_pi,Nat.cast_prod,← prod_inv_distrib]
    rfl
  change (∑ x : RowChoice F v, ((rowClasses F v).weight x:ℂ)*f x) = _
  simp only [hw,Complex.ofReal_inv,Complex.ofReal_natCast,sum_div,avg,inv_mul_eq_div]

theorem T_row (g : Growth k F) (h : ℤ[X]) (v : ℕ) (a : ℤ) (q : ℕ) [NeZero q] :
    T h F v a q = (rowClasses F v).average ((rowClasses F v).factor (polynomialPhase h a q)) := by
  rw [T_eq,← rowClasses_average (F:=F) (v:=v)]
  refine congrArg (rowClasses F v).average (funext fun x => ?_)
  unfold Classes.factor
  rw [rowClasses_step (F:=F) (v:=v) x, rowClasses_residue g x]
  rfl

/-- Equation (5.7) with the exact exponent νₚ(v). -/
theorem T_primary (g : Growth k F) (h : ℤ[X]) (v : ℕ) (p : ℕ) [hp : Fact p.Prime]
    (a m : ℕ) :
    SectionFive.T h (rows F) v a (p^m) = S h F p a m (v.factorization p) := by
  rw [rows_T,T_row g]
  let D := rowClasses F v
  by_cases hv : p ∈ v.primeFactors
  · let i : ↥v.primeFactors := ⟨p,hv⟩
    have hu : NeZero (D.p i ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have hloc := D.average_primary i m (polynomialPhase h a (p^m))
    refine hloc.trans ?_
    let C := F p (v.factorization p)
    change (∑ t : C.ι, (((Fintype.card C.ι:ℝ)⁻¹:ℝ):ℂ) *
      quasiT h (C.r t) (p ^ C.f t) a (p^m)) = _
    rw [← mul_sum,Complex.ofReal_inv,Complex.ofReal_natCast,inv_mul_eq_div]
    rfl
  · have hc (i : ↥v.primeFactors) : ¬D.p i ∣ p^m := by
      intro hi
      have h := D.prime i
      have he := (hp.out.dvd_iff_eq h.ne_one).mp (h.dvd_of_dvd_pow hi)
      exact hv (he.symm ▸ i.property)
    have he : v.factorization p = 0 := Finsupp.notMem_support_iff.mp hv
    rw [Classes.average_free D hc,he]
    change (∑ x, polynomialPhase h a (p^m) x) =
      avg (fun i : (F p 0).ι => quasiT h ((F p 0).r i) (p ^ (F p 0).f i) a (p^m))
    simp_rw [fun i => (g.zero p hp.out i).1,fun i => (g.zero p hp.out i).2,
      pow_zero,avg_const]
    simp [quasiT,polynomialPhase]

/-- Equation (5.11). All numerators are chosen before any dilation. -/
theorem T_factors_progressions (h : ℤ[X]) (g : Growth k F) : Factors h F (T h F) := by
  intro a q _ hcop
  obtain ⟨A,hA,hcrt⟩ := polynomial_product h hcop
  refine ⟨A,hA,fun v _ => ?_⟩
  rw [T_row g,hcrt]
  refine prod_congr rfl fun i _ => ?_
  let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  exact (T_row g h v (A i) (i.val ^ q.factorization i.val)).symm.trans
    (T_primary g h v i.val (A i) (q.factorization i.val))

end Intersective.Paired
