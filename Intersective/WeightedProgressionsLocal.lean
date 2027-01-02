import Intersective.WeightedProgressionsFiber

/-!
# Lemma 4.4. Dependence on the primes dividing one period

For a fixed period q, the class modulo pᵏ contributes exactly
p^min(k,νₚ(q)) to the gcd. Removing any class at a prime not dividing
q leaves the sum unchanged.
-/
noncomputable section
open Finset
namespace Intersective.WeightedProgressions

theorem gcd_power {p q : ℕ} [NeZero q] (hp : p.Prime) (k : ℕ) :
    q.gcd (p^k) = p ^ min k (q.factorization p) := by
  have hp0 := pow_ne_zero k hp.ne_zero
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_right hp0) (pow_ne_zero _ hp.ne_zero)
  intro s
  rw [Nat.factorization_gcd (NeZero.ne q) hp0,hp.factorization_pow,hp.factorization_pow]
  by_cases hs : s = p
  · simp [hs,min_comm]
  · simp [hs]

namespace Classes
variable {ι : Type} [Fintype ι] (D : Classes ι) {q : ℕ} [NeZero q]

/-- Prime factorization of the gcd used to discard irrelevant classes in Lemma 4.4. -/
theorem gcd_step (x : D.Choice) (q : ℕ) [NeZero q] :
    (D.step x).gcd q = ∏ i, D.p i ^ min (D.k i (x i)) (q.factorization (D.p i)) := by
  classical
  rw [Nat.gcd_comm,step]
  generalize (univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hcop : (D.modulus x i).Coprime (∏ j ∈ s, D.modulus x j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => D.coprime x (fun he => hi (he.symm ▸ hj))
    rw [prod_insert hi,prod_insert hi,hcop.gcd_mul,ih,modulus,gcd_power (D.prime i)]

omit [NeZero q] in
/-- The gcd is unchanged if the omitted primes do not divide the period. -/
theorem gcd_restrict (s : ι → Prop) [DecidablePred s] (x : D.Choice)
    (hs : ∀ i, D.p i ∣ q → s i) :
    (D.step x).gcd q = ((D.restrict s).step (D.project s x)).gcd q := by
  let t := fun i => ¬s i
  have hc : ((D.restrict t).step (D.project t x)).Coprime q := by
    rw [step,Nat.coprime_fintype_prod_left_iff]
    intro i
    have hd : ¬D.p i.val ∣ q := fun h => i.property (hs i.val h)
    exact ((D.prime i.val).coprime_iff_not_dvd.mpr hd).pow_left _
  rw [D.step_split s x,Nat.gcd_comm,hc.gcd_mul_right_cancel_right,Nat.gcd_comm]

def factor (f : ZMod q → ℂ) (x : D.Choice) : ℂ :=
  ∑ y : ZMod q, f (D.residue x + D.step x*y)

theorem factor_restrict (s : ι → Prop) [DecidablePred s]
    (hs : ∀ i, D.p i ∣ q → s i) (f : ZMod q → ℂ) (x : D.Choice) :
    D.factor f x = (D.restrict s).factor f (D.project s x) := by
  have hr := (D.residue_restrict s x).of_dvd (Nat.gcd_dvd_left _ q)
  rw [factor,factor,affine_sum,affine_sum,D.gcd_restrict s x hs]
  have he (y : ZMod q) :
      y.val ≡ D.residue x [MOD ((D.restrict s).step (D.project s x)).gcd q] ↔
      y.val ≡ (D.restrict s).residue (D.project s x)
        [MOD ((D.restrict s).step (D.project s x)).gcd q] :=
    ⟨fun h => h.trans hr,fun h => h.trans hr.symm⟩
  simp only [he]

variable [DecidableEq ι]

/-- The second assertion of Lemma 4.4. The right side uses only the
classes and weights at the primes dividing q. -/
theorem local_average (f : ZMod q → ℂ) :
    D.average (D.factor f) =
      let E := D.restrict (fun i => D.p i ∣ q)
      E.average (E.factor f) := by
  let s := fun i => D.p i ∣ q
  exact (congrArg D.average (funext (D.factor_restrict s (fun _ h => h) f))).trans
    (D.average_restrict s _)

end Classes
end Intersective.WeightedProgressions
