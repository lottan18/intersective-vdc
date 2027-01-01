import Intersective.BourgainEnergy
import Intersective.VMVTDefs

/-! # Power sums of tuples in the Vinogradov shift argument

For a degree d+1 polynomial the low power sums are those of orders
0 through d−1. The geometric sum over shifts depends only on the
difference of the d-th power sums, multiplied by d+1. For any prescribed
difference, the number of pairs of tuples is at most the zero-difference
count in the Vinogradov mean value theorem.
-/

noncomputable section
open Finset

namespace Intersective.Bourgain

abbrev Tuple (s M : ℕ) := Fin s → Fin M

variable {s M : ℕ}

def moment (j : ℕ) (x : Tuple s M) : ℤ := ∑ i, ((x i).val : ℤ)^j

def key (d : ℕ) (x : Tuple s M) (j : Fin d) : ℤ := moment j.val x

def freq (d : ℕ) (p : Tuple s M × Tuple s M) : ℤ :=
  (↑(d+1) : ℤ) * (moment d p.2 - moment d p.1)

def criticalCount (s d M : ℕ) :=
  #{xy : Tuple s M × Tuple s M | ∀ j : Fin d,
    (∑ i, ((xy.1 i).val : ℤ)^(j.val+1)) = ∑ i, ((xy.2 i).val : ℤ)^(j.val+1)}

theorem moment_nonneg (j : ℕ) (x : Tuple s M) : 0 ≤ moment j x :=
  sum_nonneg fun _ _ => by positivity

theorem moment_le (j : ℕ) (x : Tuple s M) : moment j x ≤ (s:ℤ) * (M:ℤ)^j := by
  calc
    _ ≤ ∑ _ : Fin s, (M:ℤ)^j := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (x i).isLt.le) _
    _ = _ := by simp

theorem key_card (d : ℕ) (hM : 1 ≤ M) :
    #(univ.image (key (s := s) (M := M) d)) ≤ (s+1)^d * M^(d*(d-1)/2) := by
  let K (j : Fin d) := Icc (0:ℤ) (↑s * (M:ℤ)^j.val)
  have hsub : univ.image (key (s := s) (M := M) d) ⊆ Fintype.piFinset K := by
    intro f hf
    obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr ⟨moment_nonneg _ _, moment_le _ _⟩
  refine (card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ j : Fin d, (s+1)*M^j.val := by
      apply prod_le_prod
      intro j _
      have he : #(K j) = s * M^j.val + 1 := by
        unfold K
        rw [Int.card_Icc, sub_zero, ← Int.natCast_pow, ← Int.natCast_mul,
          ← Int.natCast_succ, Int.toNat_natCast]
      rw [he, add_mul, one_mul]
      exact Nat.add_le_add_left (one_le_pow₀ hM) _
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun j => j), sum_range_id]

theorem freq_bound (d : ℕ) (p : Tuple s M × Tuple s M) :
    |freq d p| ≤ (↑((d+1)*s*M^d) : ℤ) := by
  have h : |moment d p.2 - moment d p.1| ≤ (s:ℤ) * (M:ℤ)^d := by
    rw [abs_le]
    constructor <;> linarith [moment_nonneg d p.1, moment_nonneg d p.2,
      moment_le d p.1, moment_le d p.2]
  rw [freq, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ ↑(d+1))]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℤ) ≤ ↑(d+1))).trans_eq ?_
  push_cast
  ring

private def full (d : ℕ) (b : ℤ) (x : Tuple s M) : (Fin d → ℤ) × ℤ :=
  (key d x, (↑(d+1):ℤ) * moment d x + b)

private theorem full_energy (d : ℕ) :
    #(matchesOf (full (s := s) (M := M) d 0) (full d 0)) ≤ criticalCount s d M := by
  apply card_le_card
  intro p hp
  have he := mem_matches.mp hp
  simp only [full, Prod.mk.injEq, add_zero] at he
  have hd := mul_left_cancel₀ (by positivity : (↑(d+1):ℤ) ≠ 0) he.2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro j
  change moment (j.val+1) p.1 = moment (j.val+1) p.2
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt j.isLt) with hj | hj
  · rw [← Nat.succ_eq_add_one, hj, hd]
  · exact congrFun he.1 ⟨j.val+1,hj⟩

theorem freq_count (d : ℕ) (m : ℤ) :
    #((matchesOf (key (s := s) (M := M) d) (key d)).filter fun p => freq d p = m) ≤
      criticalCount s d M := by
  have he : matchesOf (full (s := s) (M := M) d m) (full d m) =
      matchesOf (full (s := s) (M := M) d 0) (full d 0) := by
    ext p
    simp [full]
  refine le_trans ?_ ((count_mixed_le _ _ he.symm).trans ?_)
  · apply card_le_card
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
    rw [mem_matches]
    simp only [full, Prod.mk.injEq, add_zero]
    exact ⟨mem_matches.mp hp₁, by rw [← hp₂, freq, mul_sub]; ring⟩
  · rw [he]
    exact full_energy d

end Intersective.Bourgain
