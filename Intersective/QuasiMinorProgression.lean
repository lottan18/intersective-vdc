import Intersective.QuasiMinorDefs

/-! # Appendix A. The unweighted progression sum

Translate a nonempty progression to the consecutive integers 0, …, M−1.
The leading coefficient of the resulting polynomial is aₖ v^k θ.
-/

noncomputable section
open Polynomial Finset

namespace Intersective.QuasiMinor

def progressionPoly (h : ℤ[X]) (b v : ℕ) (θ : ℝ) : ℝ[X] :=
  C θ * (h.comp (C (b:ℤ) + C (v:ℤ) * X)).map (Int.castRingHom ℝ)

private theorem affine_degree (b : ℕ) {v : ℕ} (hv : 0 < v) :
    (C (b:ℤ) + C (v:ℤ) * X).natDegree = 1 := by
  have hv' : (v:ℤ) ≠ 0 := by positivity
  rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_C_mul_X _ hv']
  rw [natDegree_C, natDegree_C_mul_X _ hv']
  decide

private theorem affine_leading (b : ℕ) {v : ℕ} (hv : 0 < v) :
    (C (b:ℤ) + C (v:ℤ) * X).leadingCoeff = (v:ℤ) := by
  rw [leadingCoeff_add_of_degree_lt, leadingCoeff_C_mul_X]
  apply degree_lt_degree
  rw [natDegree_C, natDegree_C_mul_X _ (by positivity)]
  decide

theorem progression_degree (h : ℤ[X]) (b : ℕ) {v : ℕ} (hv : 0 < v) (θ : ℝ) :
    (progressionPoly h b v θ).natDegree ≤ h.natDegree := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
  rw [natDegree_comp, affine_degree b hv, mul_one]

theorem progression_coeff (h : ℤ[X]) (b : ℕ) {v : ℕ} (hv : 0 < v) (θ : ℝ) :
    (progressionPoly h b v θ).coeff h.natDegree =
      (h.leadingCoeff:ℝ) * (v:ℝ)^h.natDegree * θ := by
  have hc := coeff_natDegree (p := h.comp (C (b:ℤ) + C (v:ℤ) * X))
  rw [natDegree_comp, affine_degree b hv, mul_one,
    leadingCoeff_comp (by rw [affine_degree b hv]; decide), affine_leading b hv] at hc
  rw [progressionPoly, coeff_C_mul, coeff_map, hc]
  change θ * (↑(h.leadingCoeff * (v:ℤ)^h.natDegree) : ℝ) = _
  push_cast
  ring

theorem progression_eval (h : ℤ[X]) (b v : ℕ) (θ : ℝ) (j : ℕ) :
    (progressionPoly h b v θ).eval (j:ℝ) =
      θ * (↑(h.eval (↑(b+j*v) : ℤ)) : ℝ) := by
  rw [progressionPoly, eval_mul, eval_C]
  have he : (j:ℝ) = (Int.castRingHom ℝ) (j:ℤ) := by simp
  rw [he, eval_map_apply, eval_comp, eval_add, eval_C, eval_mul, eval_C, eval_X]
  simp [mul_comm]

/-- Translate a partial progression to its least member plus a multiple of v. -/
theorem translate {n₀ t r v : ℕ} (hv : 0 < v)
    (hs : ((Icc n₀ t).filter fun n => n % v = r).Nonempty) :
    ∃ b M : ℕ, 1 ≤ M ∧ M ≤ t/v+1 ∧ ∀ f : ℕ → ℂ,
      ∑ n ∈ Icc n₀ t with n % v = r, f n = ∑ j ∈ range M, f (b+j*v) := by
  let s := (Icc n₀ t).filter fun n => n % v = r
  let b := s.min' hs
  have hb : b ∈ s := min'_mem s hs
  obtain ⟨hb0,hbr⟩ := mem_filter.mp hb
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb0
  refine ⟨b, (t-b)/v + 1, Nat.succ_pos _,
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le t b)) 1, ?_⟩
  intro f
  symm
  apply sum_bij (fun j _ => b+j*v)
  · intro j hj
    have hj' := (Nat.le_div_iff_mul_le hv).mp (Nat.le_of_lt_succ (mem_range.mp hj))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by simpa using hbr⟩
  · intro i _ j _ hij
    exact mul_right_cancel₀ hv.ne' (Nat.add_left_cancel hij)
  · intro n hn
    have hbn : b ≤ n := min'_le s n hn
    obtain ⟨hnt,hnr⟩ := mem_filter.mp hn
    have hnt' := (mem_Icc.mp hnt).2
    have hd : v ∣ n-b := Nat.ModEq.dvd' (hbr.trans hnr.symm)
    exact ⟨(n-b)/v, mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.sub_le_sub_right hnt' b))),
      by rw [Nat.div_mul_cancel hd, Nat.add_sub_of_le hbn]⟩
  · intro _ _
    rfl

end Intersective.QuasiMinor
