import Intersective.WeightedProgressions

/-! # Lemma 5.4 at a single prime power -/
noncomputable section
open Finset
namespace Intersective.WeightedProgressions.Classes
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Classes ι)

/-- Averaging a function of one coordinate over the whole product
recovers the original weights at that coordinate. -/
theorem coordinate (i : ι) (f : D.A i → ℂ) :
    D.average (fun x => f (x i)) = ∑ t, (D.w i t:ℂ)*f t := by
  let g : ∀ j, D.A j → ℂ := Function.update (fun j _ => (1:ℂ)) i f
  have hi : g i = f := by simp [g]
  have hj (j : ι) (hne : j ≠ i) (t : D.A j) : g j t = 1 := by simp [g,hne]
  have hx (x : D.Choice) : ∏ j, g j (x j) = f (x i) := by
    rw [prod_eq_single_of_mem i (mem_univ _),hi]
    exact fun j _ hne => hj j hne _
  calc
    _ = ∑ x : D.Choice, ∏ j, (D.w j (x j):ℂ)*g j (x j) := by
      simp only [prod_mul_distrib,hx,average,weight,Complex.ofReal_prod]
    _ = ∏ j, ∑ t : D.A j, (D.w j t:ℂ)*g j t :=
      (Fintype.prod_sum (fun j t => (D.w j t:ℂ)*g j t)).symm
    _ = _ := by
      rw [prod_eq_single_of_mem i (mem_univ _),hi]
      intro j _ hne
      simp only [hj j hne,mul_one,← Complex.ofReal_sum,D.total,Complex.ofReal_one]

/-- When every choice gives the same sum, the average leaves it unchanged. -/
theorem average_const (c : ℂ) : D.average (fun _ => c) = c := by
  rw [average,← sum_mul,← Complex.ofReal_sum,D.weight_sum,Complex.ofReal_one,one_mul]

omit [DecidableEq ι] in
/-- If q is a power of one of the chosen primes, only the choice at
that prime remains. -/
theorem factor_primary (i : ι) (m : ℕ) [NeZero (D.p i ^ m)]
    (f : ZMod (D.p i ^ m) → ℂ) (x : D.Choice) :
    D.factor f x =
      ∑ y : ZMod (D.p i ^ m), f (D.r i (x i) + D.modulus x i*y) := by
  classical
  have hcop : (∏ j ∈ univ.erase i, D.modulus x j).Coprime (D.p i ^ m) := by
    refine Nat.coprime_prod_left_iff.mpr fun j hj => ?_
    exact ((Nat.coprime_primes (D.prime j) (D.prime i)).mpr
      (D.distinct.ne (mem_erase.mp hj).1)).pow _ _
  have hd : (D.step x).gcd (D.p i ^ m) = (D.modulus x i).gcd (D.p i ^ m) := by
    rw [step,← mul_prod_erase _ _ (mem_univ i),Nat.gcd_comm,hcop.gcd_mul_right_cancel_right,
      Nat.gcd_comm]
  rw [factor,affine_sum,affine_sum,hd]
  have hr := (D.residue_mod x i).of_dvd (Nat.gcd_dvd_left _ (D.p i ^ m))
  have he (y : ZMod (D.p i ^ m)) :
      y.val ≡ D.residue x [MOD (D.modulus x i).gcd (D.p i ^ m)] ↔
      y.val ≡ D.r i (x i) [MOD (D.modulus x i).gcd (D.p i ^ m)] :=
    ⟨fun h => h.trans hr,fun h => h.trans hr.symm⟩
  simp only [he]

theorem average_primary (i : ι) (m : ℕ) [NeZero (D.p i ^ m)]
    (f : ZMod (D.p i ^ m) → ℂ) :
    D.average (D.factor f) =
      ∑ t, (D.w i t:ℂ) * ∑ y : ZMod (D.p i ^ m), f (D.r i t + (D.p i ^ D.k i t:ℕ)*y) := by
  refine Eq.trans ?_ (D.coordinate i (fun t => ∑ y : ZMod (D.p i ^ m),
    f (D.r i t + (D.p i ^ D.k i t:ℕ)*y)))
  exact congrArg D.average (funext (D.factor_primary i m f))

/-- Outside the selected primes, the step is a unit. -/
theorem average_free {q : ℕ} [NeZero q] (hc : ∀ i, ¬D.p i ∣ q) (f : ZMod q → ℂ) :
    D.average (D.factor f) = ∑ y, f y := by
  refine Eq.trans ?_ (D.average_const _)
  refine congrArg D.average (funext fun x => ?_)
  have hs : (D.step x).Coprime q :=
    Nat.coprime_fintype_prod_left_iff.mpr fun i =>
      ((D.prime i).coprime_iff_not_dvd.mpr (hc i)).pow_left _
  let hu := (ZMod.isUnit_iff_coprime (D.step x) q).mpr hs
  exact Fintype.sum_equiv (hu.unit.mulLeft.trans (Equiv.addLeft (D.residue x:ZMod q)))
    _ _ (fun _ => rfl)

end Intersective.WeightedProgressions.Classes
