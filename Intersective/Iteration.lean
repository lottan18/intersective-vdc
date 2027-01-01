import Intersective.GeneralStep
import Intersective.Digits
import Intersective.Rescale
import Intersective.ValueCount
import Intersective.Greedy

/-! The first grid average and the remaining m−1 averages. -/
open Finset Polynomial Real Filter
noncomputable section
namespace Intersective

/-- Theorem 1(ii), the lower bound. No symmetry hypothesis is needed. -/
theorem power_lower (h : ℤ[X]) (hk : 2 ≤ h.natDegree) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * (N:ℝ) ^ (-(1:ℝ) / h.natDegree) ≤ delta (values h) N := by
  obtain ⟨C,hC,hc⟩ := value_count h hk
  refine ⟨1 / (2*(C+1)), by positivity, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with N hcount hN
  have hsize := hcount (freqs (values h) N)
    (fun n hn => ⟨(mem_freqs.mp hn).1.2, (mem_freqs.mp hn).2⟩)
  have h0 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ht := one_le_rpow h0 (by positivity : 0 ≤ (1:ℝ)/h.natDegree)
  refine le_trans ?_ (greedy_delta (F := values h) (fun h => h.1 rfl) N hN)
  rw [neg_div, rpow_neg (by positivity), ← div_eq_mul_inv, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

def allValues (h : ℤ[X]) : Set ℤ := {z | z ≠ 0 ∧ ∃ n : ℤ, h.eval n = z}

theorem delta_mono {F G : Set ℤ} (h : F ⊆ G) (N : ℕ) : delta G N ≤ delta F N := by
  classical
  have sub : freqs F N ⊆ freqs G N := fun _ hn =>
    mem_freqs.mpr ⟨(mem_freqs.mp hn).1, (mem_freqs.mp hn).2.imp (@h _) (@h _)⟩
  apply le_delta
  intro a₀ a hw
  let b (n : ℕ) := if n ∈ freqs F N then a n else 0
  have he (x : ℝ) : cosineSum (freqs G N) id b a₀ x = cosineSum (freqs F N) id a a₀ x := by
    unfold cosineSum
    rw [← sum_subset sub (f := fun n => b n * cos (2 * π * ((id n : ℕ) : ℝ) * x))
      (fun n _ hn => by simp [b, hn])]
    exact congrArg (a₀ + ·) (sum_congr rfl fun n hn => by simp [b, hn])
  exact delta_le (a := b) ⟨fun x => by rw [he]; exact hw.1 _, by rw [he]; exact hw.2⟩

theorem stage_nonneg {S : Finset ℕ} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ} {a₀ : ℝ}
    (h : ∀ x, 0 ≤ cosineSum S id a a₀ x) (j : ℕ) (x : ℝ) :
    0 ≤ stage S Q j a a₀ x := by
  induction j generalizing x with
  | zero => rw [stage_zero]; exact h _
  | succ j ih =>
    rw [stage_succ]
    exact div_nonneg (sum_nonneg fun b _ => ih _) (by positivity)

def DigitProperties (h : ℤ[X]) (R p : ℕ) : Prop :=
  (∀ v ∈ firstDigits h p, -v ∉ firstDigits h p) ∧
  (∀ b : ZMod p, b ≠ 0 → ∀ v, b ^ R * v ∈ firstDigits h p ↔ v ∈ firstDigits h p)

theorem iterate_grid {h : ℤ[X]} {N : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}
    (hw : Witness (allValues h) N a₀ a) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (Q : ℕ) [NeZero Q] (hQ : Q = ∏ p ∈ P, p) (hK : 1 ≤ P.card)
    {y : ℝ} (hy : 0 ≤ y) (hPy : ∀ p ∈ P, (p:ℝ) ≤ y) (hs : 1 ≤ log (2 * (Q:ℝ)))
    {R : ℕ} (hR : 0 < R) (hd : ∀ p ∈ P, DigitProperties h R p)
    (m : ℕ) (hm : N < Q ^ (m+1)) :
    loss y R P.card Q ^ m / Q ≤ a₀ := by
  let _ : ∀ i : ↥P, Fact i.val.Prime := fun i => ⟨hp _ i.property⟩
  let S := freqs (allValues h) N
  have hpos : 0 < loss y R P.card Q := by unfold loss; positivity
  have hstage : ∀ j : ℕ, loss y R P.card Q ^ j / Q ≤ stage S Q (j+1) a a₀ 0 := by
    intro j
    induction j with
    | zero =>
      rw [stage_succ, pow_zero]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have he : stage S Q 0 a a₀ ((0 + (0 : ZMod Q).val) / Q) = 1 := by
        simp only [ZMod.val_zero, Nat.cast_zero, add_zero, zero_div, stage_zero]
        exact hw.2
      exact he.ge.trans (single_le_sum (f := fun x : ZMod Q =>
        stage S Q 0 a a₀ ((0 + x.val) / Q)) (fun x _ => stage_nonneg hw.1 _ _) (mem_univ 0))
    | succ j ih =>
      let k := j+1
      have hu (i : ↥P) : ¬i.val ∣ Q / i.val := by
        rw [hQ]; exact prod_unit P hp _ i.property
      have hdv (i : ↥P) : i.val ∣ Q := by
        rw [hQ]; exact dvd_prod_of_mem (fun n => n) i.property
      choose D hD using fun i : ↥P =>
        digit_sign (j := k) h (hdv i) (hu i) (Nat.succ_pos j)
          (hd _ i.property).1 (hd _ i.property).2
      have hdg : ∀ n ∈ layer S Q k,
          (∀ i : ↥P, (n : ZMod i.val) ≠ 0 → (D i).φ n = 1) ∨
          (∀ i : ↥P, -(n : ZMod i.val) ≠ 0 → (D i).φ (-n) = 1) := by
        intro n hn
        rcases (mem_freqs.mp (mem_layer.mp hn)).2 with hplus | hminus
        · left
          intro i
          simpa using hD i (n:ℤ) (by simpa using hplus.2)
        · right
          intro i
          simpa using hD i (-(n:ℤ)) (by simpa using hminus.2)
      have h0 : 0 < stage S Q k a a₀ 0 := lt_of_lt_of_le (div_pos (pow_pos hpos j) (Nat.cast_pos.mpr (NeZero.pos Q))) ih
      have hcomp := general_comparison (a := fun n => a (Q^k * n)) (a₀ := a₀) D hdg
        (stage_nonneg (Q := Q) hw.1 k) h0 (fun i => hPy _ i.property) hR hy hK Q hQ hs
      rw [stage_succ S Q (j+1), pow_succ', mul_div_assoc]
      simp only [zero_add]
      exact (mul_le_mul_of_nonneg_left ih hpos.le).trans hcomp
  have hS : S ⊆ Icc 1 N := fun n hn => mem_Icc.mpr (mem_freqs.mp hn).1
  exact (hstage m).trans_eq (stage_final hS hm a a₀ 0)

end Intersective
