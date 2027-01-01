import Intersective.BourgainMoments

/-! # Translating the Weyl sum inside a common interval

For each shift h in [0,N), write x = j+h. All translated variables
belong to [0,2N). For a given pair of tuples, the shifts h for which
both tuples contribute form an interval of integers of length at most N.
-/

noncomputable section
open Finset Polynomial
open scoped ComplexConjugate

namespace Intersective.Bourgain

variable {s M N : ℕ}

def phase (P : ℝ[X]) (h : ℤ) (x : Tuple s M) : ℝ :=
  ∑ i, P.eval (((x i).val : ℝ) - h)

abbrev inside (N : ℕ) (h : ℤ) (x : Tuple s M) : Prop :=
  ∀ i, h ≤ ((x i).val:ℤ) ∧ ((x i).val:ℤ) < h + N

def term (P : ℝ[X]) (N : ℕ) (h : ℤ) (x : Tuple s M) : ℂ :=
  if inside N h x then quasiPhase (phase P h x) else 0

def shifts (N : ℕ) (p : Tuple s M × Tuple s M) : Finset ℤ :=
  (Ico (0:ℤ) N).filter fun h => inside N h p.1 ∧ inside N h p.2

private theorem single (P : ℝ[X]) {h : ℤ} (hh : h ∈ Ico (0:ℤ) N) :
    (∑ x : Fin (2*N) with h ≤ (x.val:ℤ) ∧ (x.val:ℤ) < h + N,
      quasiPhase (P.eval ((x.val:ℝ) - h))) =
    ∑ j ∈ range N, quasiPhase (P.eval (j:ℝ)) := by
  obtain ⟨hh₁,hh₂⟩ := mem_Ico.mp hh
  apply sum_bij (fun (x : Fin (2*N)) _ => ((x.val:ℤ)-h).toNat)
  · intro x hx
    obtain ⟨_,hx₁,hx₂⟩ := mem_filter.mp hx
    exact mem_range.mpr (by omega)
  · intro x hx y hy he
    obtain ⟨_,hx₁,_⟩ := mem_filter.mp hx
    obtain ⟨_,hy₁,_⟩ := mem_filter.mp hy
    exact Fin.ext (by omega)
  · intro j hj
    have hj' := mem_range.mp hj
    refine ⟨⟨j+h.toNat,by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;>
      dsimp only <;> omega
  · intro x hx
    obtain ⟨_,hx₁,_⟩ := mem_filter.mp hx
    have he : (x.val:ℝ) - h = (↑((x.val:ℤ)-h).toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hx₁)).symm
    rw [he]

private theorem phase_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    quasiPhase (∑ i, f i) = ∏ i, quasiPhase (f i) := by
  simp only [quasiPhase, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

theorem shift_eq (P : ℝ[X]) (s : ℕ) {h : ℤ} (hh : h ∈ Ico (0:ℤ) N) :
    ∑ x : Tuple s (2*N), term P N h x =
      (∑ j ∈ range N, quasiPhase (P.eval (j:ℝ))) ^ s := by
  let U : Finset (Fin (2*N)) :=
    univ.filter fun x => h ≤ (x.val:ℤ) ∧ (x.val:ℤ) < h + N
  have he : (univ.filter (inside N h) : Finset (Tuple s (2*N))) =
      Fintype.piFinset (fun _ : Fin s => U) := by
    ext x
    simp [Fintype.mem_piFinset, U, inside]
  unfold term
  rw [← sum_filter, he]
  have hp := prod_univ_sum (fun _ : Fin s => U)
    (fun _ x => quasiPhase (P.eval ((x.val:ℝ)-h)))
  simp only [phase, phase_sum]
  rw [← hp, prod_const, card_univ, Fintype.card_fin]
  exact congrArg (fun z : ℂ => z ^ s) (single P hh)

theorem shifts_interval (p : Tuple s M × Tuple s M) (N : ℕ) :
    ∃ a b : ℤ, b - a ≤ N ∧ shifts N p = Ico a b := by
  let T := shifts N p
  by_cases he : T.Nonempty
  · let a := T.min' he
    let b := T.max' he
    have ha : a ∈ T := min'_mem _ he
    have hb : b ∈ T := max'_mem _ he
    obtain ⟨ha₀,hax,hay⟩ := mem_filter.mp ha
    obtain ⟨hb₀,hbx,hby⟩ := mem_filter.mp hb
    obtain ⟨ha₁,ha₂⟩ := mem_Ico.mp ha₀
    obtain ⟨hb₁,hb₂⟩ := mem_Ico.mp hb₀
    refine ⟨a,b+1,by omega,?_⟩
    ext h
    constructor
    · intro hh
      have hl : a ≤ h := min'_le _ _ hh
      have hu : h ≤ b := le_max' _ _ hh
      exact mem_Ico.mpr ⟨hl,by omega⟩
    · intro hh
      obtain ⟨hl,hu⟩ := mem_Ico.mp hh
      have hu' : h ≤ b := by omega
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩, ?_, ?_⟩
      · exact fun i => ⟨hu'.trans (hbx i).1, (hax i).2.trans_le (by omega)⟩
      · exact fun i => ⟨hu'.trans (hby i).1, (hay i).2.trans_le (by omega)⟩
  · exact ⟨0,0,by omega,by rw [Ico_self]; exact not_nonempty_iff_eq_empty.mp he⟩

private theorem phase_sub (x y : ℝ) :
    quasiPhase x * conj (quasiPhase y) = quasiPhase (x-y) := by
  rw [sub_eq_add_neg, quasiPhase_add]
  simp [quasiPhase, ← Complex.exp_conj, map_ofNat]

theorem pair_eq (P : ℝ[X]) (N : ℕ) (p : Tuple s M × Tuple s M) :
    ∑ h ∈ Ico (0:ℤ) N, term P N h p.1 * conj (term P N h p.2) =
      ∑ h ∈ shifts N p, quasiPhase (phase P h p.1 - phase P h p.2) := by
  rw [shifts, sum_filter]
  refine sum_congr rfl fun h _ => ?_
  unfold term
  split_ifs <;> first | exact phase_sub _ _ | simp_all

end Intersective.Bourgain
