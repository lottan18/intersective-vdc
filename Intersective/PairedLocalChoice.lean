import Intersective.PairedLocalGood

/-! # The choice at a single prime, independent of a and m -/

noncomputable section
open Polynomial Finset
namespace Intersective.Paired

/-- At exponent zero the progression is unrestricted. The input C n
specifies the progression at positive exponent n+1. -/
def columns (C : ℕ → Column) : ℕ → Column
  | 0 => single 0 0
  | n+1 => C n

variable {h : ℤ[X]} {B : Finset ℕ} {A : ℝ} {X₀ p : ℕ} [hp : Fact p.Prime]

/-- A family of columns at p, with an additive loss M in the exponent
of the common difference. -/
structure Choice (h : ℤ[X]) (B : Finset ℕ) (A : ℝ) (X₀ p : ℕ) [Fact p.Prime]
    (C : ℕ → Column) (M : ℕ) : Prop where
  lower : ∀ n i, n+1 ≤ (C n).f i
  upper : ∀ n i, (C n).f i ≤ h.natDegree*(n+1) + M
  no_loss : X₀ < p → M = 0
  bad : ∀ (a m : ℕ), 0 < m → a.Coprime (p^m) → p ∈ B →
    ∃ J ≤ m, QuasiLocal (h.natDegree:ℝ) A p m J (fun n => (C n).average h p a m)
  good : ∀ (a m : ℕ), 0 < m → a.Coprime (p^m) → p ∉ B →
    Good h.natDegree p m (fun j => (columns C j).average h p a m)
  first : ∀ (a m : ℕ), 0 < m → a.Coprime (p^m) → X₀ < p →
    ‖(C 0).average h p a m‖ ≤ (12*(h.natDegree:ℝ)^2 / Real.sqrt p) * (p:ℝ)^m

/-- At a bad prime, shift the local sequence of Section 5 by one.
The root is fixed before the power of p is specified. -/
theorem choice_bad (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h)
    (hA : 0 ≤ A) (hCN : ChenNechaev h.natDegree A)
    (hb : p ∈ B) (hsmall : p ≤ X₀) :
    Choice h B A X₀ p (fun n => atRoot (quasiRoot h hi p) (n+1)) 0 := by
  refine ⟨fun _ _ => le_rfl,?_,fun _ => rfl,?_,fun _ _ _ _ hn => (hn hb).elim,
    fun _ _ _ _ hl => (hl.not_ge hsmall).elim⟩
  · intro n i
    exact (Nat.le_mul_of_pos_left _ (show 0 < h.natDegree by omega)).trans (Nat.le_add_right _ _)
  intro a m hm ha _
  simp_rw [atRoot_average]
  exact bad_progression hk hA hCN (quasiRoot_eval h hi p) (padicUnit_of_coprime hm ha) m

/-- At a small good prime, perturb both roots from the first column onward. -/
theorem choice_small (hb : p ∉ B) (hsmall : p ≤ X₀)
    (D : Perturbation h p) (he : 0 < D.e) :
    Choice h B A X₀ p D.column D.loss := by
  refine ⟨D.lower,D.upper,fun hl => (hl.not_ge hsmall).elim,
    fun _ _ _ _ hn => (hb hn).elim,?_,fun _ _ _ _ hl => (hl.not_ge hsmall).elim⟩
  intro a m hm ha _
  exact D.good (padicUnit_of_coprime hm ha) hm (fun _ _ => rfl)
    (fun hz => (he.ne' hz).elim)

/-- At a large prime the first column comes from Cₚ, and all subsequent
columns use perturbations with unit parameters. -/
def largeColumns (D : Perturbation h p)
    (hne : (pairSet (h.map (algebraMap ℤ (ZMod p)))).Nonempty) : ℕ → Column
  | 0 => onCurve h p hne
  | n+1 => D.column (n+1)

theorem choice_large (hb : p ∉ B) (hlt : 2^(4*h.natDegree+12) < p)
    (D : Perturbation h p) (hu : D.Unshifted)
    (hne : (pairSet (h.map (algebraMap ℤ (ZMod p)))).Nonempty)
    (hbound : ∀ t : ZMod p, t ≠ 0 →
      ‖pairAverage (h.map (algebraMap ℤ (ZMod p))) t‖ ≤
        12 * (h.natDegree : ℝ)^2 / Real.sqrt p) :
    Choice h B A X₀ p (largeColumns D hne) D.loss := by
  refine ⟨?_,?_,fun _ => D.no_loss hu,fun _ _ _ _ hn => (hb hn).elim,?_,?_⟩
  · rintro (_|n) i
    · exact le_rfl
    · exact D.lower (n+1) i
  · rintro (_|n) i
    · change 1 ≤ h.natDegree*(0+1)+D.loss
      have hd := (mem_Icc.mp D.hk).1.trans (mem_Icc.mp D.hk).2
      omega
    · exact D.upper (n+1) i
  · intro a m hm ha _
    have ha' := padicUnit_of_coprime hm ha
    refine D.good ha' hm ?_ (fun _ => ⟨hu.2.2.1,
      Perturbation.curve_first ha' hm hlt hne hbound⟩)
    rintro (_|n) hn
    · rw [hu.2.2.2.1] at hn
      exact (lt_irrefl 0 hn).elim
    · rfl
  · intro a m hm ha _
    exact onCurve_bound (padicUnit_of_coprime hm ha) hm hne hbound

end Intersective.Paired
