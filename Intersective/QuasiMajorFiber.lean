import Intersective.QuasiMajorDefs
import Intersective.QuasiCRTDefs

/-! The rational part of the phase on a progression modulo v is constant
on each of the q subprogressions modulo vq.  Summing the errors with
the normalization 1/q leaves the uniform error of one subprogression.
-/
noncomputable section
open Finset Polynomial

namespace Intersective

theorem quasiPhase_rat (a b : ℤ) (q : ℕ) [NeZero q] :
    quasiPhase ((a / (q:ℝ)) * b) =
      ZMod.stdAddChar ((a:ZMod q) * (b:ZMod q)) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_intCast, quasiPhase]
  congr 1
  push_cast
  ring

namespace QuasiMajor
variable {q : ℕ} [NeZero q]

def sample (h : ℤ[X]) (H η : ℝ) (n : ℕ) : ℂ :=
  (quasiSmooth h.natDegree H n : ℂ) * quasiPhase (η * ((h.eval (n : ℤ) : ℤ) : ℝ))

def sampled (h : ℤ[X]) (i M n₀ X : ℕ) (H η : ℝ) : ℂ :=
  (M:ℂ) * ∑ n ∈ Icc n₀ X with n % M = i, sample h H η n

def char (h : ℤ[X]) (r v : ℕ) (a : ℤ) (x : ZMod q) : ℂ :=
  ZMod.stdAddChar ((a:ZMod q) * aeval ((r:ZMod q) + v*x) h)

theorem lift_lt {r v : ℕ} (hr : r < v) (x : ZMod q) : r + v*x.val < v*q := by
  have h := Nat.mul_le_mul_left v (x.val_lt)
  rw [Nat.mul_succ] at h
  omega

theorem fiber {r v n : ℕ} (hr : r < v) (x : ZMod q) :
    (n % v = r ∧ ((n / v : ℕ) : ZMod q) = x) ↔ n % (v*q) = r + v*x.val := by
  have hv : 0 < v := by omega
  constructor
  · rintro ⟨hn, rfl⟩
    rw [← hn, ZMod.val_natCast, ← Nat.mod_mul_right_div_self,
      ← Nat.mod_mul_right_mod n v q]
    exact (Nat.mod_add_div _ _).symm
  · intro hn
    constructor
    · rw [← Nat.mod_mul_right_mod n v q, hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · apply ZMod.val_injective q
      rw [ZMod.val_natCast, ← Nat.mod_mul_right_div_self, hn,
        Nat.add_mul_div_left _ _ hv, Nat.div_eq_of_lt hr, Nat.zero_add]

theorem char_apply (h : ℤ[X]) (a : ℤ) {r v n : ℕ}
    (x : ZMod q) (hr : n % v = r) (hx : ((n / v : ℕ) : ZMod q) = x) :
    char h r v a x = quasiPhase ((a / (q:ℝ)) * ((h.eval (n:ℤ) : ℤ) : ℝ)) := by
  have hn : (r:ZMod q) + v*x = algebraMap ℤ (ZMod q) (n:ℤ) := by
    rw [← hr, ← hx, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    simp
  rw [char, hn, aeval_def, eval₂_at_apply, quasiPhase_rat]
  rfl

theorem decomposition (h : ℤ[X]) {r v : ℕ} (hr : r < v)
    (n₀ X : ℕ) (H η : ℝ) (a : ℤ) (q : ℕ) [NeZero q] :
    quasiSum h r v n₀ X H (a / (q:ℝ) + η) =
      (∑ x : ZMod q, char h r v a x * sampled h (r+v*x.val) (v*q) n₀ X H η) / q := by
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  rw [quasiSum, ← sum_fiberwise _ (fun n => ((n / v : ℕ) : ZMod q)), eq_div_iff hq,
    Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  unfold sampled
  rw [filter_filter, show {n ∈ Icc n₀ X | n % v = r ∧ ((n / v : ℕ) : ZMod q) = x} =
      {n ∈ Icc n₀ X | n % (v*q) = r + v*x.val} by
    ext n; simp only [mem_filter, fiber hr]]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn₁, hn₂⟩ := (fiber hr x).mpr (mem_filter.mp hn).2
  rw [sample, char_apply h a x hn₁ hn₂, add_mul, quasiPhase_add, Nat.cast_mul]
  ring

theorem average_error (h : ℤ[X]) {r v : ℕ} (hr : r < v) (n₀ X : ℕ)
    (H η : ℝ) (a : ℤ) (q : ℕ) [NeZero q] (I : ℂ) (E : ℝ)
    (herr : ∀ i < v*q, ‖sampled h i (v*q) n₀ X H η - I‖ ≤ E) :
    ‖quasiSum h r v n₀ X H (a / (q:ℝ) + η) - quasiT h r v a q / q * I‖ ≤ E := by
  have hq : (0:ℝ) < q := by exact_mod_cast (NeZero.pos q)
  rw [decomposition h hr, div_mul_eq_mul_div, ← sub_div, norm_div, Complex.norm_natCast,
    div_le_iff₀ hq]
  change ‖_ - (∑ x : ZMod q, char h r v a x) * I‖ ≤ _
  rw [sum_mul, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _x : ZMod q, E) ?_ ?_)
  · refine sum_le_sum fun x _ => ?_
    rw [← mul_sub, norm_mul, char, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
    exact herr _ (lift_lt hr x)
  · simp [ZMod.card, mul_comm]

end QuasiMajor
end Intersective
