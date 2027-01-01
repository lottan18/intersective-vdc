import Intersective.BourgainPhase

/-! # The shifted moment estimate

Cauchy–Schwarz on the low power sums, followed by summation in the
shift, reduces the moment to a sum of geometric progression bounds.
Each frequency occurs no more often than the Vinogradov count.
-/

noncomputable section
open Polynomial Finset
open scoped ComplexConjugate

namespace Intersective.Bourgain

variable {s M d N : ℕ} {P : ℝ[X]}

theorem freq_sum (s M d : ℕ) (w : ℤ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    ∑ p ∈ matchesOf (key (s := s) (M := M) d) (key d), w (freq d p) ≤
      (criticalCount s d M:ℝ) * ∑ m ∈ Icc (-↑((d+1)*s*M^d):ℤ) ↑((d+1)*s*M^d), w m := by
  let T := matchesOf (key (s := s) (M := M) d) (key d)
  let U := Icc (-↑((d+1)*s*M^d):ℤ) ↑((d+1)*s*M^d)
  have hm : ∀ p ∈ T, freq d p ∈ U :=
    fun p _ => mem_Icc.mpr (abs_le.mp (freq_bound _ _))
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_le_sum fun m _ => ?_
  calc
    _ = ∑ _p ∈ T with freq d _p = m, w m := by
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (freq_count _ _)) (hw _)

theorem shifted_moment (s : ℕ) (hN : 1 ≤ N) (hP : P.natDegree ≤ d+1) :
    (N:ℝ) * ‖∑ j ∈ range N, quasiPhase (P.eval (j:ℝ))‖ ^ (2*s) ≤
      (↑((s+1)^d * (2*N)^(d*(d-1)/2)) : ℝ) * (criticalCount s d (2*N):ℝ) *
      ∑ m ∈ Icc (-↑((d+1)*s*(2*N)^d):ℤ) ↑((d+1)*s*(2*N)^d),
        Real.linearExpBound N ((m:ℝ) * P.coeff (d+1)) := by
  let H := Ico (0:ℤ) N
  let f := key (s := s) (M := 2*N) d
  let F : ℤ → Tuple s (2*N) → ℂ := term P N
  let S := ∑ j ∈ range N, quasiPhase (P.eval (j:ℝ))
  have hc := cauchy_shifts f H F (S^s) (fun _ hh => shift_eq P s hh)
  have hH : #H = N := by simp [H, Int.card_Ico]
  rw [hH, norm_pow, ← pow_mul, mul_comm s 2] at hc
  have hcard := key_card (s := s) d (show 1 ≤ 2*N by omega)
  let w (m : ℤ) := Real.linearExpBound N ((m:ℝ) * P.coeff (d+1))
  have hw : ∀ m, 0 ≤ w m := fun _ => Real.linearExpBound_nonneg _ _
  refine hc.trans ?_
  rw [mul_assoc (↑((s+1)^d * (2*N)^(d*(d-1)/2)) : ℝ)]
  refine mul_le_mul (Nat.cast_le.mpr hcard) ?_ (sum_nonneg fun _ _ => norm_nonneg _)
    (Nat.cast_nonneg _)
  refine le_trans ?_ (freq_sum s (2*N) d w hw)
  exact sum_le_sum fun p hp => pair_bound hP (mem_matches.mp hp) N

end Intersective.Bourgain
