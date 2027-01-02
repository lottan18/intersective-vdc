import Intersective.WeightedProgressionsPrimeClasses

/-!
# Section 11. The factor φ(v)/φ(vq)

For fixed v this ratio is multiplicative in q, including the case
where v and q have a common factor. This lets us keep the original
normalization when applying Lemma 4.4.
-/
noncomputable section
open Finset
open Intersective.WeightedProgressions
namespace Intersective.Shifted
variable {v q : ℕ}

private theorem ratio_gcd (hv : 0 < v) (hq : 0 < q) :
    (v.totient:ℂ) / ((v*q).totient:ℂ) =
      ((v.gcd q).totient:ℂ) / ((q.totient:ℂ) * (v.gcd q:ℂ)) := by
  have h₁ : ((v*q).totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.mul_pos hv hq)).ne'
  have h₂ : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have h₃ : (v.gcd q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_ne_zero_right hq.ne')
  rw [div_eq_div_iff h₁ (mul_ne_zero h₂ h₃), ← mul_assoc]
  exact_mod_cast (Nat.totient_gcd_mul_totient_mul v q).symm

theorem normalization_mul (hv : 0 < v) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) :
    (v.totient:ℂ) / ((v*(a*b)).totient:ℂ) =
      (v.totient:ℂ) / ((v*a).totient:ℂ) * ((v.totient:ℂ) / ((v*b).totient:ℂ)) := by
  have hd : (v.gcd a).Coprime (v.gcd b) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right _ _) hc)
  rw [ratio_gcd hv (Nat.mul_pos ha hb),ratio_gcd hv ha,ratio_gcd hv hb,
    hc.gcd_mul,Nat.totient_mul hc,Nat.totient_mul hd]
  push_cast
  rw [mul_div_mul_comm]
  ring

theorem normalization_product {J : Type} (Q : J → ℕ) [∀ j, NeZero (Q j)]
    (hv : 0 < v) (hc : Pairwise (fun i j => (Q i).Coprime (Q j))) (t : Finset J) :
    (v.totient:ℂ) / ((v*(∏ j ∈ t, Q j)).totient:ℂ) =
      ∏ j ∈ t, (v.totient:ℂ) / ((v*Q j).totient:ℂ) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty,mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hv).ne')
  | @insert i t hi ih =>
    have h : (Q i).Coprime (∏ j ∈ t, Q j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => hc (fun he => hi (he.symm ▸ hj))
    rw [prod_insert hi,prod_insert hi,
      normalization_mul hv (NeZero.pos _) (prod_pos fun _ _ => NeZero.pos _) h,ih]

section
variable {J : Type} [Fintype J] {Q : J → ℕ} [∀ j, NeZero (Q j)]
  {A : J → ℤ} {a : ℤ} [NeZero q]

private theorem unitPhase_product (he : q = ∏ j, Q j)
    (hφ : ∀ n : ℕ, phase a q ((n:ZMod q)-1) =
      ∏ j, phase (A j) (Q j) ((n:ZMod (Q j))-1)) (n : ℕ) :
    unitPhase a q n = ∏ j, unitPhase (A j) (Q j) n := by
  have h : IsUnit (n:ZMod q) ↔ ∀ j, IsUnit (n:ZMod (Q j)) := by
    simp only [ZMod.isUnit_iff_coprime,he,Nat.coprime_fintype_prod_right_iff]
  simp only [unitPhase,prod_ite_zero,mem_univ,forall_const,h,hφ]

/-- The original normalization splits part by part. The remaining
unnormalized averages factor by Lemma 4.4 with each phase extended by
zero outside the units. -/
theorem T_multiplicative (hv : Squarefree v) (he : q = ∏ j, Q j)
    (hc : Pairwise (fun i j => (Q i).Coprime (Q j)))
    (hφ : ∀ n : ℕ, phase a q ((n:ZMod q)-1) =
      ∏ j, phase (A j) (Q j) ((n:ZMod (Q j))-1)) :
    T a q v = ∏ j, T (A j) (Q j) v := by
  subst q
  let D := pairClasses v
  let f (j : J) := unitPhase (A j) (Q j)
  have h (x : D.Choice) : D.factor (unitPhase a (∏ j, Q j)) x =
      productSum Q f (D.residue x) (D.step x) := by
    unfold Classes.factor productSum
    refine sum_congr rfl fun y _ => ?_
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,f] using
      unitPhase_product rfl hφ (D.residue x + D.step x*y.val)
  simp_rw [T_as_average _ hv]
  rw [normalization_product Q (Nat.pos_of_ne_zero hv.ne_zero) hc, prod_mul_distrib]
  congr 1
  exact (congrArg D.average (funext h)).trans (D.multiplicative hc f)

end
end Intersective.Shifted
