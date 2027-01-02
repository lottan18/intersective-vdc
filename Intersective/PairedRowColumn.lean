import Intersective.PairedLocal

/-!
# Section 7. Reversing an ordered pair in one column

We keep the original first-row indexing throughout. The permutation at each
prime remembers the second entry, even when two progressions coincide.
-/
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Intersective.Paired

/-- The size of the pair set for h(X) + h(Y) = 0, extended by zero away from primes. -/
def curveCount (h : ℤ[X]) (p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (pairSet (h.map (algebraMap ℤ (ZMod p)))).card
  else 0

/-- The number of ordered choices at a prime dividing v. -/
def columnCount (h : ℤ[X]) (B : Finset ℕ) (X₀ p j : ℕ) : ℕ :=
  if p ∈ B then 1 else if X₀ < p ∧ j = 1 then curveCount h p else 2 * (p-1)

structure Exchange (h : ℤ[X]) (B : Finset ℕ) (p : ℕ) [Fact p.Prime] (C : Column) where
  flip : C.ι → C.ι
  twice : Function.Involutive flip
  fixed : p ∈ B → ∀ i, flip i = i
  conjugate : p ∉ B → ∀ (i : C.ι) (a m : ℕ), 0 < m → a.Coprime (p^m) →
    quasiT h (C.r i) (p ^ C.f i) a (p^m) =
      conj (quasiT h (C.r (flip i)) (p ^ C.f (flip i)) a (p^m))

def Ordered (h : ℤ[X]) (B : Finset ℕ) (X₀ p j : ℕ) [Fact p.Prime] (C : Column) : Prop :=
  Nonempty (Exchange h B p C) ∧ Fintype.card C.ι = columnCount h B X₀ p j

variable {h : ℤ[X]} {B : Finset ℕ} {X₀ p : ℕ} [hp : Fact p.Prime]

theorem ordered_bad (hb : p ∈ B) (z : ℤ_[p]) (j : ℕ) :
    Ordered h B X₀ p j (atRoot z j) := by
  refine ⟨⟨⟨id,fun _ => rfl,fun _ _ => rfl,fun hn => (hn hb).elim⟩⟩,?_⟩
  change Fintype.card Unit = _
  simp [columnCount,hb]

/-- Reverse the perturbed pair at fixed t. -/
theorem ordered_perturbation (hb : p ∉ B) (D : Perturbation h p) {n : ℕ}
    (hn : 0 < n + D.e) (hd : ¬ (X₀ < p ∧ n+1 = 1)) :
    Ordered h B X₀ p (n+1) (D.column n) := by
  let flip : (ZMod p)ˣ × Bool → (ZMod p)ˣ × Bool := fun t => (t.1,!t.2)
  refine ⟨⟨⟨flip,?_,fun hm => (hb hm).elim,?_⟩⟩,?_⟩
  · change Function.Involutive flip
    rintro ⟨t,b⟩
    simp [flip]
  · intro _ i a m hm ha
    have ht := D.conjugate hn (padicUnit_of_coprime hm ha)
    change (ZMod p)ˣ × Bool at i
    rcases i with ⟨t,_|_⟩
    · exact (show quasiT h (D.r' n t) (p ^ D.f' n) a (p^m) =
        conj (quasiT h (D.r n t) (p ^ D.f n) a (p^m)) by
        rw [ht t m,starRingEnd_self_apply])
    · exact ht t m
  · rw [D.length,columnCount,ite_eq_right hb,ite_eq_right hd]

def exchangePoint {H : (ZMod p)[X]} (z : pairSet H) : pairSet H :=
  ⟨z.val.swap,by
    obtain ⟨hx,hy⟩ := mem_pairSet.mp z.property
    exact mem_pairSet.mpr ⟨(add_comm _ _).trans hx, by
      simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm] using hy⟩⟩

/-- For the pair curve, use the involution (r,r') ↦ (r',r) of Cₚ. -/
theorem ordered_curve (hb : p ∉ B) (hlarge : X₀ < p)
    (hne : (pairSet (h.map (algebraMap ℤ (ZMod p)))).Nonempty) :
    Ordered h B X₀ p 1 (onCurve h p hne) := by
  let H := h.map (algebraMap ℤ (ZMod p))
  refine ⟨⟨⟨exchangePoint (H := H),?_,fun hm => (hb hm).elim,?_⟩⟩,?_⟩
  · intro z
    rfl
  · intro _ i a m hm ha
    change ↥(pairSet H) at i
    change quasiT h i.val.1.val (p ^ 1) a (p^m) =
      conj (quasiT h i.val.2.val (p ^ 1) a (p^m))
    rw [quasiT_progression, quasiT_progression, pow_one]
    apply case_four_conjugate _ (padicUnit_of_coprime hm ha)
    simp
  · change Fintype.card ↥(pairSet H) = _
    simp [columnCount,hb,hlarge,curveCount,hp.out,H]

theorem ordered_large (hb : p ∉ B) (hlarge : X₀ < p)
    (D : Perturbation h p)
    (hne : (pairSet (h.map (algebraMap ℤ (ZMod p)))).Nonempty) (n : ℕ) :
    Ordered h B X₀ p (n+1) (largeColumns D hne n) := by
  cases n with
  | zero => exact ordered_curve hb hlarge hne
  | succ n => exact ordered_perturbation hb D (n := n+1) (by omega) (by omega)

end Intersective.Paired
