import Intersective.WeightedProgressionsLocal

/-! # Lemma 5.4. Multiplicativity of averages over progressions -/
noncomputable section
open Finset
namespace Intersective.WeightedProgressions

/-- A periodic function on the integers can be evaluated on the finite
residue ring of its period. -/
theorem periodic {q : ℕ} [NeZero q] {f : ℤ → ℂ}
    (hf : Function.Periodic f (q:ℤ)) (n : ℤ) :
    f (↑(n:ZMod q).val) = f n := by
  have hd : (q:ℤ) ∣ (↑(n:ZMod q).val:ℤ) - n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨t,ht⟩ := hd
  rw [sub_eq_iff_eq_add.mp ht,add_comm,mul_comm]
  simpa using hf.int_mul t n

namespace Classes
variable {ι J : Type} [Fintype ι] [DecidableEq ι] (D : Classes ι)
  {q : J → ℕ} [∀ j, NeZero (q j)]

/-- Distinct periods depend on disjoint sets of primes. Split off the
primes dividing the first period, then continue with the remaining ones. -/
theorem average_product (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (f : ∀ j, ZMod (q j) → ℂ) (t : Finset J) :
    D.average (fun x => ∏ j ∈ t, D.factor (f j) x) =
      ∏ j ∈ t, D.average (D.factor (f j)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [prod_empty] using D.average_one
  | @insert j t hj ih =>
    let s := fun i => D.p i ∣ q j
    let u := fun i => ¬s i
    have hu (k : J) (hk : k ∈ t) (i : ι) (hd : D.p i ∣ q k) : u i := by
      intro hj'
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,D.prime i,hj',hd⟩)
        (hc (fun he => hj (he.symm ▸ hk)))
    simp only [prod_insert hj]
    rw [← ih]
    refine D.independent s ((D.restrict s).factor (f j))
      (fun x => ∏ k ∈ t, (D.restrict u).factor (f k) x)
      (D.factor_restrict s (fun _ h => h) (f j)) ?_
    intro x
    exact prod_congr rfl fun k hk => D.factor_restrict u (hu k hk) (f k) x

variable [Fintype J]

/-- Lemma 5.4 on finite residue rings. The individual factors reduce to
the restricted collections by `local_average`. -/
theorem multiplicative (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (f : ∀ j, ZMod (q j) → ℂ) :
    D.average (fun x => productSum q f (D.residue x) (D.step x)) =
      ∏ j, D.average (D.factor (f j)) := by
  simp_rw [fixed hc f]
  exact D.average_product hc f univ

/-- Integer formulation. Each summation variable is represented by its
least nonnegative residue. -/
theorem multiplicative_periodic (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (f : J → ℤ → ℂ) (hf : ∀ j, Function.Periodic (f j) (q j:ℤ)) :
    letI := product_neZero q
    D.average (fun x => ∑ y : ZMod (∏ j, q j),
      ∏ j, f j (D.residue x + (D.step x:ℤ) * y.val)) =
      ∏ j, D.average (fun x => ∑ y : ZMod (q j), f j (D.residue x + (D.step x:ℤ) * y.val)) := by
  let := product_neZero q
  let g (j : J) (z : ZMod (q j)) := f j z.val
  have he (j : J) (r ℓ y : ℕ) :
      g j (r + (ℓ:ZMod (q j))*y) = f j (r + (ℓ:ℤ)*y) := by
    simpa [g] using periodic (hf j) (r + (ℓ:ℤ)*y)
  have he' (j : J) (r ℓ : ℕ) (y : ZMod (q j)) :
      g j (r + (ℓ:ZMod (q j))*y) = f j (r + (ℓ:ℤ)*y.val) := by
    simpa only [ZMod.natCast_zmod_val] using he j r ℓ y.val
  have h := D.multiplicative hc g
  unfold factor at h
  simp only [productSum,he,he'] at h
  exact h

omit [Fintype J] [∀ j, NeZero (q j)] in
/-- The second assertion in the same integer notation. -/
theorem local_periodic {m : ℕ} [NeZero m] {f : ℤ → ℂ}
    (hf : Function.Periodic f (m:ℤ)) :
    D.average (fun x => ∑ y : ZMod m, f (D.residue x + (D.step x:ℤ)*y.val)) =
      let E := D.restrict (fun i => D.p i ∣ m)
      E.average (fun x => ∑ y : ZMod m, f (E.residue x + (E.step x:ℤ)*y.val)) := by
  have he (r ℓ : ℕ) (y : ZMod m) : f ((r + (ℓ:ZMod m)*y).val) = f (r + (ℓ:ℤ)*y.val) := by
    simpa using periodic hf (r + (ℓ:ℤ)*y.val)
  have h := D.local_average (fun z : ZMod m => f z.val)
  unfold factor at h
  simpa only [he] using h

end Classes
end Intersective.WeightedProgressions
