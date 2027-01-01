import Intersective.QuasiCRTFactors
import Intersective.QuasiUpperDefs
import Intersective.PowerCircle
import Intersective.QuasiLocal

/-! # The columns of progressions in Sections 7 and 8

Each index is a choice of ordered pair. Its first row is the progression
r + p^f ℤ. Indices retain multiplicity, even for identical rows.
-/
noncomputable section
open Polynomial Finset Real Filter
namespace Intersective.Paired

structure Column where
  ι : Type
  fin : Fintype ι
  ne : Nonempty ι
  r : ι → ℕ
  f : ι → ℕ

attribute [instance] Column.fin Column.ne

abbrev Family := ℕ → ℕ → Column

def S (h : ℤ[X]) (F : Family) (p : ℕ) [Fact p.Prime] (a m j : ℕ) : ℂ :=
  (∑ i : (F p j).ι, quasiT h ((F p j).r i) (p ^ (F p j).f i) a (p^m)) /
    Fintype.card (F p j).ι

structure Growth (k : ℕ) (F : Family) : Prop where
  zero : ∀ p : ℕ, p.Prime → ∀ i, (F p 0).r i = 0 ∧ (F p 0).f i = 0
  lower : ∀ p : ℕ, p.Prime → ∀ j i, j ≤ (F p j).f i
  upper : ∃ X₀ M : ℕ, ∀ p : ℕ, p.Prime → ∀ j i,
    (F p j).f i ≤ k*j + if p ≤ X₀ then M else 0

def Good (k p m : ℕ) (U : ℕ → ℂ) : Prop :=
  ∃ J ≤ m, (∀ j, J ≤ j → U (j+1) = (p:ℂ)^m) ∧
    (∀ j, j+1 < J → U (j+1) = 0) ∧
    (0 < J → (U J).im = 0 ∧ (2^(4*k)<p →
      ‖U J‖ ≤ (2*(k:ℝ)^2 / Real.sqrt p) * (p:ℝ)^m ∨
      (2^(4*k+12)<p ∧ ‖U J‖ ≤ (12*(k:ℝ)^2 / Real.sqrt p) * (p:ℝ)^m)))

structure LocalEstimates (h : ℤ[X]) (F : Family) (B : Finset ℕ) (A : ℝ) : Prop where
  bad : ∀ (p : ℕ) [Fact p.Prime] (a m : ℕ), 0 < m → a.Coprime (p^m) → p ∈ B →
    ∃ J ≤ m, QuasiLocal (h.natDegree:ℝ) A p m J (fun j => S h F p a m (j+1))
  good : ∀ (p : ℕ) [Fact p.Prime] (a m : ℕ), 0 < m → a.Coprime (p^m) → p ∉ B →
    Good h.natDegree p m (S h F p a m)
  first : ∃ X₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (a m : ℕ), 0 < m → a.Coprime (p^m) → X₀ < p →
    ‖S h F p a m 1‖ ≤ (12*(h.natDegree:ℝ)^2 / Real.sqrt p) * (p:ℝ)^m

def Factors (h : ℤ[X]) (F : Family) (T : ℕ → ℤ → ℕ → ℂ) : Prop :=
  ∀ {a : ℤ} {q : ℕ} [NeZero q], a.natAbs.Coprime q →
    ∃ A : q.primeFactors → ℕ,
      (∀ p, (A p).Coprime (p.val ^ q.factorization p.val)) ∧
      ∀ v : ℕ, 0 < v → T v a q = ∏ p : q.primeFactors,
        letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
        S h F p.val (A p) (q.factorization p.val) (v.factorization p.val)

def b (σ : ℝ) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (p:ℝ) ^ (-σ * ((d.factorization p - 1 : ℕ) : ℝ))

def weight (V : ℕ) (σ : ℝ) := divisorWeight V (b σ)

def CompleteControl (h : ℤ[X]) (T : ℕ → ℤ → ℕ → ℂ) (σ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
    let X := quasiX h N
    let V := powerCutoff h.natDegree X
    ∀ (a : ℤ) (q : ℕ), 0<q → a.natAbs.Coprime q →
      (q:ℝ) ≤ (h.leadingCoeff:ℝ)*X^(2/3:ℝ) →
      ∃ z : ℂ, z ∈ quarterSector ∧
        ‖(∑ v ∈ Icc 1 ⌊V⌋₊, (weight ⌊V⌋₊ σ v : ℂ) * T v a q) - z‖ ≤
          (q:ℝ) * (C * (V ^ (-σ/2) * X^ε))

end Intersective.Paired
