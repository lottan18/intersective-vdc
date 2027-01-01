import Intersective.PrimeCRTFactors
import Intersective.QuasiCRTCharacter
import Mathlib.Algebra.Group.Pi.Units

/-!
# The CRT on weighted unit averages

For a squarefree modulus the reduction to the product of the prime
residue rings preserves both the uniform counting measure on units and
the independent choices of the two residue classes.
-/

noncomputable section
open Finset
namespace Intersective.Shifted

variable {n q d : ℕ}

/-- The CRT equivalence over the primes dividing a squarefree integer. -/
def crt (hn : Squarefree n) : ZMod n ≃+* ((p : ↥n.primeFactors) → ZMod p.val) := by
  let m (i : ↥n.primeFactors) := i.val
  have hprod : n = ∏ i, m i := by
    exact (Nat.prod_primeFactors_of_squarefree hn).symm.trans
      (prod_coe_sort n.primeFactors (fun p => p)).symm
  have hco : Pairwise (Function.onFun Nat.Coprime m) := by
    intro i j h
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
      (Nat.prime_of_mem_primeFactors j.property)).mpr (h ∘ Subtype.ext)
  exact (ZMod.ringEquivCongr hprod).trans (ZMod.prodEquivPi m hco)

theorem crt_apply (hn : Squarefree n) (x : ZMod n) (i : ↥n.primeFactors) :
    crt hn x i = ZMod.cast x := by
  have hi := (Nat.mem_primeFactors.mp i.property).2.1
  have he : (Pi.evalRingHom (fun i : ↥n.primeFactors => ZMod i.val) i).comp
      (crt hn).toRingHom = ZMod.castHom hi (ZMod i.val) := Subsingleton.elim _ _
  exact DFunLike.congr_fun he x

/-- Coordinate projection for values represented in a larger modulus. -/
theorem cast_cast {s : ℕ} (hs : s ∣ q) (hq : q ∣ n) (x : ZMod n) :
    ZMod.cast (ZMod.cast x : ZMod q) = (ZMod.cast x : ZMod s) :=
  DFunLike.congr_fun (ZMod.castHom_comp hs hq) x

private theorem neZero_pf (i : ↥n.primeFactors) : NeZero i.val :=
  ⟨(Nat.prime_of_mem_primeFactors i.property).ne_zero⟩

/-- Decomposing the phase at a reduced squarefree denominator. -/
theorem phase_prod {a : ℤ} (hq : Squarefree q) (ha : a.natAbs.Coprime q) :
    ∃ A : ℕ → ℕ, (∀ p ∈ q.primeFactors, (A p).Coprime p) ∧
      ∀ x : ZMod q, phase a q x = ∏ p ∈ q.primeFactors, phase (A p) p (ZMod.cast x) := by
  let : NeZero q := ⟨hq.ne_zero⟩
  let : ∀ i : ↥q.primeFactors, NeZero i.val := neZero_pf
  obtain ⟨B,hB,hφ⟩ := crtCharacter (fun i : ↥q.primeFactors => i.val) (crt hq) a ha
  let A (p : ℕ) := if hp : p ∈ q.primeFactors then B ⟨p,hp⟩ else 0
  refine ⟨A, fun p hp => ?_, fun x => ?_⟩
  · simpa only [A, dite_eq_left hp] using hB ⟨p,hp⟩
  · rw [phase_eq, hφ, ← prod_coe_sort q.primeFactors]
    refine prod_congr rfl fun i _ => ?_
    rw [crt_apply, phase_eq, Int.cast_natCast]
    simp only [A, dite_eq_left i.property]

/-- The unnormalized sums and denominators each split under the CRT. -/
theorem unitMean_prod (hn : Squarefree n) (f : (p : ℕ) → ZMod p → ℂ) :
    unitMean n (fun y => ∏ p ∈ n.primeFactors, f p (ZMod.cast y)) =
      ∏ p ∈ n.primeFactors, unitMean p (f p) := by
  classical
  let : NeZero n := ⟨hn.ne_zero⟩
  let : ∀ i : ↥n.primeFactors, NeZero i.val := neZero_pf
  let e : (ZMod n)ˣ ≃* ((i : ↥n.primeFactors) → (ZMod i.val)ˣ) :=
    (Units.mapEquiv (crt hn).toMulEquiv).trans MulEquiv.piUnits
  have hφ : n.totient = ∏ i : ↥n.primeFactors, i.val.totient := by
    have hc := Fintype.card_congr e.toEquiv
    rw [Fintype.card_pi] at hc
    simp only [ZMod.card_units_eq_totient] at hc
    exact hc
  simp only [← prod_coe_sort n.primeFactors]
  rw [unitMean_eq_sum, hφ, Nat.cast_prod]
  simp_rw [unitMean_eq_sum]
  rw [prod_div_distrib, Fintype.prod_sum]
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ fun y => ?_
  refine prod_congr rfl fun i _ => ?_
  change f i.val (ZMod.cast (y : ZMod n)) = f i.val (crt hn y i)
  rw [crt_apply]

theorem unitMean_prod_shift (hn : Squarefree n) (f : (p : ℕ) → ZMod p → ℂ) :
    unitMean n (fun y => ∏ p ∈ n.primeFactors, f p (ZMod.cast (y - 1))) =
      ∏ p ∈ n.primeFactors, unitMean p (fun y => f p (y-1)) := by
  rw [← unitMean_prod hn (fun p y => f p (y-1))]
  refine congrArg (unitMean n) (funext fun y => prod_congr rfl fun p hp => ?_)
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  rw [ZMod.cast_sub hd, ZMod.cast_one hd]

theorem squarefree_lcm (hd : Squarefree d) (hq : Squarefree q) :
    Squarefree (d.lcm q) := by
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero hd.ne_zero hq.ne_zero)]
  intro p
  rw [Nat.factorization_lcm hd.ne_zero hq.ne_zero, Finsupp.sup_apply]
  exact sup_le ((Nat.squarefree_iff_factorization_le_one hd.ne_zero).mp hd p)
    ((Nat.squarefree_iff_factorization_le_one hq.ne_zero).mp hq p)

theorem primeFactors_lcm (hd : d ≠ 0) (hq : q ≠ 0) :
    (d.lcm q).primeFactors = d.primeFactors ∪ q.primeFactors := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨hp,hpm,-⟩ := Nat.mem_primeFactors.mp hp
    rcases hp.dvd_mul.mp (hpm.trans (Nat.lcm_dvd_mul _ _)) with h|h
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp,h,hd⟩)
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,h,hq⟩)
  · have h := Nat.lcm_ne_zero hd hq
    exact union_subset (Nat.primeFactors_mono (Nat.dvd_lcm_left _ _) h)
      (Nat.primeFactors_mono (Nat.dvd_lcm_right _ _) h)

end Intersective.Shifted
