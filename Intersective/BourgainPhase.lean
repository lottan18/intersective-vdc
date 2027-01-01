import Intersective.BourgainShift
import PaperLib.NumberTheory.ExponentialSum.WeylDifferencing
import Mathlib.Algebra.Polynomial.Taylor

/-! # Linearization in the shift

Taylor expansion at −h shows that the coefficient of degree d in a
polynomial of degree at most d+1 is affine in h. Thus for a pair of
tuples whose power sums agree through degree d−1, the difference of
the two phases depends linearly on h with the prescribed frequency.
-/

noncomputable section
open Finset Polynomial
open scoped ComplexConjugate

namespace Intersective.Bourgain

variable {s M d : ℕ} {P : ℝ[X]}

private theorem taylor_top (hP : P.natDegree ≤ d+1) (h : ℝ) :
    (taylor h P).coeff (d+1) = P.coeff (d+1) := by
  have he : (hasseDeriv (d+1) P).natDegree < 1 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le _ _) (by omega)
  rw [taylor_coeff, eval_eq_sum_range' he]
  simp [hasseDeriv_coeff]

private theorem taylor_next (hP : P.natDegree ≤ d+1) (h : ℝ) :
    (taylor h P).coeff d = P.coeff d + (↑(d+1):ℝ) * P.coeff (d+1) * h := by
  have he : (hasseDeriv d P).natDegree < 2 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le _ _) (by omega)
  rw [taylor_coeff, eval_eq_sum_range' he, sum_range_succ, sum_range_one]
  simp only [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    pow_zero, mul_one, pow_one, add_comm 1 d, Nat.choose_succ_self_right]

private theorem phase_eval (hP : P.natDegree ≤ d+1) (h : ℤ) (x : Tuple s M) :
    phase P h x =
      (∑ j ∈ range d, (taylor (-(h:ℝ)) P).coeff j * (moment j x:ℝ)) +
        (P.coeff d + (↑(d+1):ℝ) * P.coeff (d+1) * (-(h:ℝ))) * (moment d x:ℝ) +
        P.coeff (d+1) * (moment (d+1) x:ℝ) := by
  have hdeg : (taylor (-(h:ℝ)) P).natDegree < d+1+1 := by
    rw [natDegree_taylor]
    exact Nat.lt_succ_of_le hP
  have hsum : phase P h x =
      ∑ j ∈ range (d+1+1), (taylor (-(h:ℝ)) P).coeff j * (moment j x:ℝ) := by
    unfold phase moment
    simp only [sub_eq_add_neg, ← taylor_eval, eval_eq_sum_range' hdeg,
      Int.cast_sum, Int.cast_pow, Int.cast_natCast, mul_sum]
    exact sum_comm
  rw [hsum, sum_range_succ, sum_range_succ, taylor_top hP, taylor_next hP]

theorem linear_phase (hP : P.natDegree ≤ d+1) {p : Tuple s M × Tuple s M}
    (hp : key d p.1 = key d p.2) :
    ∃ c : ℝ, ∀ h : ℤ, phase P h p.1 - phase P h p.2 =
      (freq d p:ℝ) * P.coeff (d+1) * (h:ℝ) + c := by
  refine ⟨P.coeff d * ((moment d p.1:ℝ) - moment d p.2) +
    P.coeff (d+1) * ((moment (d+1) p.1:ℝ) - moment (d+1) p.2), ?_⟩
  intro h
  have he :
      (∑ j ∈ range d, (taylor (-(h:ℝ)) P).coeff j * (moment j p.1:ℝ)) =
      (∑ j ∈ range d, (taylor (-(h:ℝ)) P).coeff j * (moment j p.2:ℝ)) := by
    refine sum_congr rfl fun j hj => ?_
    have hm : moment j p.1 = moment j p.2 := congrFun hp ⟨j,mem_range.mp hj⟩
    rw [hm]
  rw [phase_eval hP h p.1, phase_eval hP h p.2, he, freq]
  push_cast
  ring

private theorem phase_char (x : ℝ) : quasiPhase x = CircleMethod.stdExp x := by
  rw [quasiPhase, CircleMethod.stdExp]
  congr 1
  push_cast
  ring

theorem pair_bound (hP : P.natDegree ≤ d+1) {p : Tuple s M × Tuple s M}
    (hp : key d p.1 = key d p.2) (N : ℕ) :
    ‖∑ h ∈ Ico (0:ℤ) N, term P N h p.1 * conj (term P N h p.2)‖ ≤
      Real.linearExpBound N ((freq d p:ℝ) * P.coeff (d+1)) := by
  obtain ⟨c,hc⟩ := linear_phase hP hp
  obtain ⟨a,b,hab,he⟩ := shifts_interval p N
  rw [pair_eq P N p, he]
  simp only [hc, phase_char]
  exact CircleMethod.norm_sum_Ico_stdExp_linear_le_linearExpBound hab _ _

end Intersective.Bourgain
