import Intersective.PrimeProgression

/-! # Lemma 10.2. Averaging over shifts by the radical

For a squarefree dilation v, d = rad(vq) is a multiple of v. Shifting
x by j(d/v) preserves the coprimality condition in each progression
sum. If q is not squarefree the average over j vanishes.
-/
noncomputable section
open Finset
namespace Intersective.Shifted
variable {a : ℤ} {q v M : ℕ}

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

theorem dvd_rad_mul [NeZero q] (hv : Squarefree v) : v ∣ rad (v*q) := by
  have hsub := Nat.primeFactors_mono (dvd_mul_right v q) (mul_ne_zero hv.ne_zero (NeZero.ne q))
  have h := Finset.prod_dvd_prod_of_subset v.primeFactors (v*q).primeFactors (fun p => p) hsub
  rw [Nat.prod_primeFactors_of_squarefree hv] at h
  exact h

theorem not_dvd_rad_mul (v : ℕ) (hs : ¬Squarefree q) : ¬q ∣ rad (v*q) :=
  fun hd => hs ((Nat.squarefree_prod_primeFactors _).squarefree_of_dvd hd)

theorem rad_shift_zero [NeZero M] {n : ℕ} (hn : n ≠ 0) (hd : M ∣ n)
    (p : ℕ) (hp : p ∈ M.primeFactors) (j : ZMod M) :
    (ZMod.cast ((rad n : ZMod M) * j) : ZMod p) = 0 := by
  have hm := (Nat.mem_primeFactors.mp hp).2.1
  rw [ZMod.cast_mul hm, ZMod.cast_natCast hm,
    (ZMod.natCast_eq_zero_iff _ _).mpr (show p ∣ rad n from
      dvd_prod_of_mem (fun s => s) (Nat.primeFactors_mono hd hn hp)), zero_mul]

private theorem shift_unit [NeZero M] {x t : ZMod M}
    (ht : ∀ p ∈ M.primeFactors, (ZMod.cast t : ZMod p) = 0) (hx : IsUnit x) :
    IsUnit (x+t) := by
  rw [← ZMod.natCast_zmod_val (x+t), ZMod.isUnit_iff_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hv hpM
  let : Fact p.Prime := ⟨hp⟩
  have hu := (hx.map (ZMod.castHom hpM (ZMod p))).ne_zero
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hv
  rw [← ZMod.cast_eq_val, ZMod.cast_add hpM,
    ht p (Nat.mem_primeFactors.mpr ⟨hp,hpM,NeZero.ne M⟩), add_zero] at hz
  exact hu hz

theorem shift_unit_iff [NeZero M] {x t : ZMod M}
    (ht : ∀ p ∈ M.primeFactors, (ZMod.cast t : ZMod p) = 0) :
    IsUnit (x+t) ↔ IsUnit x := by
  refine ⟨fun hx => ?_, shift_unit ht⟩
  have ht' : ∀ p ∈ M.primeFactors, (ZMod.cast (-t) : ZMod p) = 0 := by
    intro p hp
    rw [ZMod.cast_neg (Nat.mem_primeFactors.mp hp).2.1, ht _ hp, neg_zero]
  simpa only [add_neg_cancel_right] using shift_unit ht' hx

theorem phase_orthogonal [NeZero q] (ha : a.natAbs.Coprime q)
    {d : ℕ} (hd : ¬q ∣ d) : ∑ j : ZMod q, phase a q (d * j) = 0 := by
  have hu : IsUnit (a : ZMod q) := by
    have hv := (ZMod.isUnit_iff_coprime _ _).mpr ha
    rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with h | h
    · rw [h,Int.cast_natCast]
      exact hv
    · rw [h,Int.cast_neg,Int.cast_natCast]
      exact hv.neg
  have hn : (a : ZMod q) * d ≠ 0 := by
    intro he
    apply hd
    rw [← ZMod.natCast_eq_zero_iff]
    apply hu.mul_right_injective
    simpa using he
  simp only [phase_eq, ← mul_assoc (a:ZMod q) (d:ZMod q), mul_comm ((a:ZMod q) * d),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ite_eq_right hn, Nat.cast_zero]

/-- Average over all q translations before applying orthogonality.
This also applies to the principal coefficient in Appendix B. -/
theorem average_translates [NeZero q] {α : Type} [Fintype α]
    (ha : a.natAbs.Coprime q) {d : ℕ} (hd : ¬q ∣ d)
    (f : α → ℂ) (e : ZMod q → α ≃ α)
    (h : ∀ x j, f (e j x) = f x * phase a q (d * j)) :
    ∑ x, f x = 0 := by
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  apply mul_left_cancel₀ hn
  calc
    _ = ∑ _j : ZMod q, ∑ x, f x := by simp [ZMod.card]
    _ = ∑ j : ZMod q, ∑ x, f (e j x) :=
      sum_congr rfl fun j _ => (Equiv.sum_comp (e j) f).symm
    _ = ∑ x, f x * (∑ j : ZMod q, phase a q (d * j)) := by
      rw [sum_comm]
      simp_rw [h, mul_sum]
    _ = _ := by rw [phase_orthogonal ha hd]; simp

def progressionSum [NeZero v] (a : ℤ) (q : ℕ) [NeZero q] (r : ZMod v) : ℂ :=
  ∑ x : ZMod q with (r.val + v*x.val).Coprime q,
    phase a q (((r.val + v*x.val : ℕ) : ZMod q) - 1)

theorem progression_zero [NeZero q] [NeZero v] (ha : a.natAbs.Coprime q)
    (hsq : ¬Squarefree q) (hv : Squarefree v) (r : ZMod v) :
    progressionSum a q r = 0 := by
  let d := rad (v*q)
  have hvd : v ∣ d := dvd_rad_mul hv
  let f := fun x : ZMod q =>
    if IsUnit ((r.val:ZMod q) + v*x) then phase a q ((r.val:ZMod q) + v*x - 1) else 0
  have heq : progressionSum a q r = ∑ x, f x := by
    rw [progressionSum,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [f,← ZMod.isUnit_iff_coprime, Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [heq]
  refine average_translates ha (not_dvd_rad_mul v hsq) f
    (fun j => Equiv.addRight (((d/v:ℕ) : ZMod q) * j)) ?_
  intro x j
  have hshift : IsUnit ((r.val:ZMod q) + v*x + d*j) ↔ IsUnit ((r.val:ZMod q) + v*x) :=
    shift_unit_iff fun p hp => rad_shift_zero
      (mul_ne_zero hv.ne_zero (NeZero.ne q)) (dvd_mul_left q v) p hp j
  simp only [f, Equiv.coe_addRight, mul_add, ← mul_assoc (v:ZMod q)
    ((d/v:ℕ):ZMod q), ← Nat.cast_mul, Nat.mul_div_cancel' hvd, ← add_assoc, hshift]
  split
  · rw [add_sub_right_comm,phase_eq,phase_eq,phase_eq,mul_add,AddChar.map_add_eq_mul]
  · rw [zero_mul]

/-- The two progression sums vanish separately for every admissible pair. -/
theorem T_eq_zero {v : ℕ} (hq : 0 < q) (ha : a.natAbs.Coprime q)
    (hsq : ¬Squarefree q) (hv : Squarefree v) : T a q v = 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero v := ⟨hv.ne_zero⟩
  rw [← pairedT_eq a hv]
  change pairAverage v (progressionSum a q) / _ = 0
  simp [pairAverage,progression_zero ha hsq hv]

end Intersective.Shifted
