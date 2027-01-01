import Intersective.WeightedProgressionsAverage

/-! # Lemma 5.4. The two uses of the Chinese remainder theorem

We use CRT for the independent local classes, and again for the
argument of the periodic functions with pairwise coprime periods.
-/
noncomputable section
open Finset
namespace Intersective.WeightedProgressions

section
variable {ι : Type} [Fintype ι] {q : ι → ℕ}

theorem modEq_product (hc : Pairwise (fun i j => (q i).Coprime (q j))) {a b : ℕ} :
    a ≡ b [MOD ∏ i, q i] ↔ ∀ i, a ≡ b [MOD q i] := by
  refine ⟨fun h i => h.of_dvd (dvd_prod_of_mem q (mem_univ i)),fun h => ?_⟩
  rw [Nat.modEq_iff_dvd, Nat.cast_prod]
  exact Fintype.prod_dvd_of_coprime (fun i j hij => (hc hij).isCoprime) fun i => (h i).dvd

theorem product_neZero (q : ι → ℕ) [∀ i, NeZero (q i)] : NeZero (∏ i, q i) :=
  ⟨prod_ne_zero_iff.mpr fun i _ => NeZero.ne (q i)⟩

/-- Each tuple of residues is attained exactly once. -/
theorem tuple_bijective [DecidableEq ι] [∀ i, NeZero (q i)] [NeZero (∏ i, q i)]
    (hc : Pairwise (fun i j => (q i).Coprime (q j))) :
    Function.Bijective (fun x : ZMod (∏ i, q i) => fun i => (x.val : ZMod (q i))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_pi, ZMod.card]⟩
  intro x y he
  have he' : x.val ≡ y.val [MOD ∏ i, q i] := (modEq_product hc).mpr fun i =>
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrFun he i)
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he'

def productSum (q : ι → ℕ) [∀ i, NeZero (q i)] (f : ∀ i, ZMod (q i) → ℂ)
    (r ℓ : ℕ) : ℂ :=
  letI := product_neZero q
  ∑ x : ZMod (∏ i, q i), ∏ i, f i (r + (ℓ:ZMod (q i))*x.val)

/-- The factorization on one fixed progression. -/
theorem fixed [∀ i, NeZero (q i)] (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (f : ∀ i, ZMod (q i) → ℂ) (r ℓ : ℕ) :
    productSum q f r ℓ = ∏ i, ∑ x : ZMod (q i), f i (r + ℓ*x) := by
  classical
  let := product_neZero q
  let e := Equiv.ofBijective _ (tuple_bijective hc)
  rw [Fintype.prod_sum (fun i => fun x : ZMod (q i) => f i (r + ℓ*x))]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end

namespace Classes
variable {ι : Type} (D : Classes ι)

def modulus (x : D.Choice) (i : ι) : ℕ := D.p i ^ D.k i (x i)

theorem modulus_ne (x : D.Choice) (i : ι) : D.modulus x i ≠ 0 :=
  pow_ne_zero _ (D.prime i).ne_zero

theorem coprime (x : D.Choice) : Pairwise (fun i j => (D.modulus x i).Coprime (D.modulus x j)) :=
  fun i j hij => ((Nat.coprime_primes (D.prime i) (D.prime j)).mpr
    (D.distinct.ne hij)).pow _ _

variable [Fintype ι]

def step (x : D.Choice) : ℕ := ∏ i, D.modulus x i

theorem step_pos (x : D.Choice) : 0 < D.step x :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i _ => D.modulus_ne x i))

def residue (x : D.Choice) : ℕ :=
  (Nat.chineseRemainderOfFinset (fun i => D.r i (x i)) (D.modulus x) univ
    (fun i _ => D.modulus_ne x i) ((D.coprime x).set_pairwise _)).val

theorem residue_lt (x : D.Choice) : D.residue x < D.step x :=
  Nat.chineseRemainderOfFinset_lt_prod _ _ _ _

theorem residue_mod (x : D.Choice) (i : ι) :
    D.residue x ≡ D.r i (x i) [MOD D.modulus x i] :=
  (Nat.chineseRemainderOfFinset (fun i => D.r i (x i)) (D.modulus x) univ
    (fun i _ => D.modulus_ne x i) ((D.coprime x).set_pairwise _)).property i (mem_univ _)

/-- The progression is precisely the intersection of the given classes. -/
theorem intersection (x : D.Choice) (n : ℕ) :
    n ≡ D.residue x [MOD D.step x] ↔ ∀ i, n ≡ D.r i (x i) [MOD D.modulus x i] := by
  rw [step,modEq_product (D.coprime x)]
  exact ⟨fun h i => (h i).trans (D.residue_mod x i),
    fun h i => (h i).trans (D.residue_mod x i).symm⟩

theorem residue_restrict (s : ι → Prop) [DecidablePred s] (x : D.Choice) :
    D.residue x ≡ (D.restrict s).residue (D.project s x)
      [MOD (D.restrict s).step (D.project s x)] :=
  ((D.restrict s).intersection _ _).mpr fun i => D.residue_mod x i.val

theorem step_split (s : ι → Prop) [DecidablePred s] (x : D.Choice) :
    D.step x = (D.restrict s).step (D.project s x) *
      (D.restrict (fun i => ¬s i)).step (D.project (fun i => ¬s i) x) :=
  (Fintype.prod_subtype_mul_prod_subtype s (D.modulus x)).symm

end Classes
end Intersective.WeightedProgressions
