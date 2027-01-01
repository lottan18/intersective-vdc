import Intersective.QuasiCRTDefs
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Lemma 5.4. Independent choices of residue classes

A finite index type names the primes in S. The modulus at a prime
may depend on the chosen class, and the weights need not be uniform.
Keeping the classes indexed also allows repeated progressions.
-/
noncomputable section
open Finset
namespace Intersective.WeightedProgressions

structure Classes (ι : Type) where
  p : ι → ℕ
  prime : ∀ i, (p i).Prime
  distinct : Function.Injective p
  A : ι → Type
  finite : ∀ i, Fintype (A i)
  k : ∀ i, A i → ℕ
  r : ∀ i, A i → ℕ
  w : ∀ i, A i → ℝ
  nonneg : ∀ i x, 0 ≤ w i x
  total : ∀ i, letI := finite i; ∑ x, w i x = 1

attribute [instance] Classes.finite

namespace Classes
variable {ι : Type} (D : Classes ι)

abbrev Choice := ∀ i, D.A i

/-- Restrict the collection of local choices to any subset of S. -/
def restrict (s : ι → Prop) : Classes (Subtype s) where
  p i := D.p i.val
  prime i := D.prime i.val
  distinct := D.distinct.comp Subtype.val_injective
  A i := D.A i.val
  finite i := D.finite i.val
  k i := D.k i.val
  r i := D.r i.val
  w i := D.w i.val
  nonneg i := D.nonneg i.val
  total i := D.total i.val

def project (s : ι → Prop) (x : D.Choice) : (D.restrict s).Choice :=
  fun i => x i.val

variable [Fintype ι] [DecidableEq ι]

def weight (x : D.Choice) : ℝ := ∏ i, D.w i (x i)

def average (F : D.Choice → ℂ) : ℂ := ∑ x, (D.weight x:ℂ) * F x

omit [DecidableEq ι] in
theorem weight_nonneg (x : D.Choice) : 0 ≤ D.weight x :=
  prod_nonneg fun i _ => D.nonneg i (x i)

theorem weight_sum : ∑ x, D.weight x = 1 := by
  rw [show D.weight = (fun x : D.Choice => ∏ i, D.w i (x i)) from rfl,
    ← Fintype.prod_sum D.w]
  simp [D.total]

theorem weight_le_one (x : D.Choice) : D.weight x ≤ 1 :=
  (single_le_sum (fun y _ => D.weight_nonneg y) (mem_univ x)).trans_eq D.weight_sum

theorem average_one : D.average (fun _ => 1) = 1 := by
  simp only [average, mul_one, ← Complex.ofReal_sum, D.weight_sum,Complex.ofReal_one]

/-- Partitioning the primes into two groups turns the weighted average
of the product into a product of weighted averages. -/
theorem split (s : ι → Prop) [DecidablePred s]
    (F : (D.restrict s).Choice → ℂ) (G : (D.restrict (fun i => ¬s i)).Choice → ℂ) :
    D.average (fun x => F (D.project s x) * G (D.project (fun i => ¬s i) x)) =
      (D.restrict s).average F * (D.restrict (fun i => ¬s i)).average G := by
  let t := fun i => ¬s i
  let e : D.Choice ≃ (D.restrict s).Choice × (D.restrict t).Choice :=
    Equiv.piEquivPiSubtypeProd s D.A
  have hw (x : D.Choice) :
      D.weight x = (D.restrict s).weight (e x).1 * (D.restrict t).weight (e x).2 :=
    (Fintype.prod_subtype_mul_prod_subtype s (fun i => D.w i (x i))).symm
  unfold average
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type' (f:=fun u v =>
    ((D.restrict s).weight u:ℂ) * F u * (((D.restrict t).weight v:ℂ) * G v))]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [hw, Complex.ofReal_mul]
  change _ * (F (e x).1 * G (e x).2) = _
  ring

theorem average_restrict (s : ι → Prop) [DecidablePred s]
    (F : (D.restrict s).Choice → ℂ) :
    D.average (fun x => F (D.project s x)) = (D.restrict s).average F := by
  simpa only [average_one,mul_one] using D.split s F (fun _ => 1)

theorem independent (s : ι → Prop) [DecidablePred s]
    {f g : D.Choice → ℂ} (F : (D.restrict s).Choice → ℂ)
    (G : (D.restrict (fun i => ¬s i)).Choice → ℂ)
    (hf : ∀ x, f x = F (D.project s x))
    (hg : ∀ x, g x = G (D.project (fun i => ¬s i) x)) :
    D.average (fun x => f x * g x) = D.average f * D.average g := by
  rw [funext hf, funext hg, D.split, D.average_restrict, D.average_restrict]

end Classes
end Intersective.WeightedProgressions
