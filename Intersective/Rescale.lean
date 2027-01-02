import Intersective.Witness

/-! # Iterating the averaging step in (10.1) with rescaled frequencies

Averaging over the Q translates retains exactly the frequencies divisible
by Q. Dividing the surviving frequencies by Q gives the next polynomial.
-/

open Finset
noncomputable section
namespace Intersective

def layer (S : Finset ℕ) (Q j : ℕ) :=
  (S.filter (fun n => Q ^ j ∣ n)).image (fun n => n / Q ^ j)

theorem mem_layer {S : Finset ℕ} {Q j m : ℕ} [NeZero Q] :
    m ∈ layer S Q j ↔ Q ^ j * m ∈ S := by
  rw [layer, mem_image]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨hS, hd⟩ := mem_filter.mp hn
    rwa [Nat.mul_div_cancel' hd]
  · intro hm
    exact ⟨Q ^ j * m, mem_filter.mpr ⟨hm, dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ (pow_pos (NeZero.pos Q) _)⟩

def stage (S : Finset ℕ) (Q j : ℕ) (a : ℕ → ℝ) (a₀ x : ℝ) :=
  cosineSum (layer S Q j) id (fun m => a (Q ^ j * m)) a₀ x

theorem stage_zero (S : Finset ℕ) (Q : ℕ) (a : ℕ → ℝ) (a₀ x : ℝ) :
    stage S Q 0 a a₀ x = cosineSum S id a a₀ x := by
  simp [stage, layer]

theorem stage_final {S : Finset ℕ} {Q m N : ℕ} [NeZero Q]
    (hS : S ⊆ Finset.Icc 1 N) (hN : N < Q ^ m) (a : ℕ → ℝ) (a₀ x : ℝ) :
    stage S Q m a a₀ x = a₀ := by
  have he : layer S Q m = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro k hk
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (hS (mem_layer.mp hk))
    exact hN.not_ge ((Nat.le_of_dvd h₁ (dvd_mul_right _ _)).trans h₂)
  simp [stage, cosineSum, he]

private theorem sum_rescaled_cos (Q : ℕ) [NeZero Q] (n : ℕ) (x : ℝ) :
    (∑ b : ZMod Q, Real.cos (2 * Real.pi * (n : ℝ) * ((x + b.val) / Q))) =
      if Q ∣ n then Real.cos (2 * Real.pi * (n : ℝ) * (x / Q)) * Q else 0 := by
  have orth : (∑ b : ZMod Q, ZMod.stdAddChar (b * (n : ZMod Q))) =
      if Q ∣ n then (Q : ℂ) else 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using
      AddChar.sum_mulShift (n : ZMod Q) (ZMod.isPrimitive_stdAddChar Q)
  have he (b : ZMod Q) : wave n ((x + b.val) / Q) =
      wave n (x / Q) * ZMod.stdAddChar (b * (n : ZMod Q)) := by
    rw [mul_comm b, ← wave_grid, add_div]
    simp only [wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [← wave_re, ← Complex.re_sum, he, ← Finset.mul_sum, orth]
  split <;> simp

/-- Exact averaging identity for the consecutive rescaled polynomials. -/
theorem stage_succ (S : Finset ℕ) (Q : ℕ) [NeZero Q] (j : ℕ) (a : ℕ → ℝ) (a₀ x : ℝ) :
    stage S Q (j + 1) a a₀ x =
      (∑ b : ZMod Q, stage S Q j a a₀ ((x + b.val) / Q)) / Q := by
  have hQ : 0 < Q := NeZero.pos Q
  have hQR : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  rw [eq_div_iff hQR]
  simp only [stage, cosineSum, id_eq, add_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [mul_comm a₀, Finset.sum_mul, Finset.sum_comm (s := univ)]
  congr 1
  simp_rw [← Finset.mul_sum, sum_rescaled_cos, mul_ite, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun k _ => Q * k) (fun n _ => n / Q) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    refine mem_filter.mpr ⟨mem_layer.mpr ?_, dvd_mul_right _ _⟩
    rw [← mul_assoc, ← pow_succ]
    exact mem_layer.mp hk
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    rw [mem_layer, pow_succ, mul_assoc, Nat.mul_div_cancel' hd]
    exact mem_layer.mp hn
  · exact fun k _ => Nat.mul_div_cancel_left k (by positivity)
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro k _
    rw [pow_succ, Nat.cast_mul, mul_assoc (Q ^ j) Q k]
    have he : 2 * Real.pi * ((Q : ℝ) * k) * (x / Q) = 2 * Real.pi * k * x := by
      field_simp
    rw [he, mul_assoc]

end Intersective
