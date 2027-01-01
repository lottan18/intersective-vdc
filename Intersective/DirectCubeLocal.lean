import Intersective.DirectCubeSign
import Intersective.WeightedProgressionsSingle

/-! # Section 4. From cubic prime powers to the full CRT product -/
noncomputable section
open Polynomial Finset
namespace Intersective.DirectCube

/-- Local complete sums at every prime power. The first constant index
is J = ⌈m/3⌉. At σ = 1/6 the weighted sum is real and nonnegative. -/
theorem local_control {p : ℕ} [Fact p.Prime] {a m : ℕ} (hm : 0 < m)
    (ha : a.Coprime (p^m)) :
    let J := (m-1)/3 + 1
    J ≤ m ∧ QuasiLocal 3 3 p m J (S p a m) ∧
      (quasiStar p J (S p a m) (1/6)).im = 0 ∧ 0 ≤ (quasiStar p J (S p a m) (1/6)).re := by
  have hu := padicUnit_of_coprime hm ha
  have hl : 3*((m-1)/3) < m := by omega
  have hh : m ≤ 3*((m-1)/3) + 3 := by omega
  exact ⟨by omega, control hu hl hh, sign hu hl hh⟩

/-- Only the valuation of the dilation affects the local factor. -/
theorem valuation (hi : Counting.IsIntersective (X^3 : ℤ[X]))
    {p : ℕ} [Fact p.Prime] (a m : ℕ) {v : ℕ} (hv : 0 < v) :
    quasiT (X^3) (quasiResidue (X^3) hi v) v a (p^m) =
      S p a m (v.factorization p) := by
  rw [quasiT_single_local _ hi a m hv, root, sum_formula,completeSum]
  refine sum_congr rfl fun x _ => ?_
  simp only [progression_eval,map_zero,map_pow,map_natCast,zero_add,aeval_X]

theorem factors : Factors := by
  classical
  intro hi a q _ hcop
  obtain ⟨A,hA,hcrt⟩ := quasiT_single_factorization (X^3) hi hcop
  let T (p : q.primeFactors) :=
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    S p.val (A p) (q.factorization p.val)
  refine ⟨fun p => (q.factorization p-1)/3+1,
    fun p => if hp : p ∈ q.primeFactors then T ⟨p,hp⟩ else 0, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpr,hd,hq⟩ := Nat.mem_primeFactors.mp hp
    let : Fact p.Prime := ⟨hpr⟩
    have hm : 0 < q.factorization p :=
      (hpr.pow_dvd_iff_le_factorization hq).mp (by simpa)
    simp only [dite_eq_left hp]
    exact local_control hm (hA ⟨p,hp⟩)
  · intro v hv
    rw [hcrt v hv, ← prod_coe_sort q.primeFactors]
    refine prod_congr rfl fun p _ => ?_
    let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    simp only [dite_eq_left p.property]
    exact valuation hi (p:=p.val) (A p) (q.factorization p.val) hv

/-- The full average is real even before CRT or truncation estimates. -/
theorem average_real (hi : Counting.IsIntersective (X^3 : ℤ[X])) (V : ℕ) (σ : ℝ)
    (a : ℤ) (q : ℕ) [NeZero q] : (quasiC (X^3) hi V σ a q).im = 0 := by
  have hr (v : ℕ) : (quasiT (X^3) 0 v a q).im = 0 := by
    rw [← Complex.conj_eq_iff_im, quasiT,map_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
    rw [← AddChar.map_neg_eq_conj, Equiv.neg_apply]
    simp only [map_pow,aeval_X,Nat.cast_zero,zero_add]
    congr 1
    ring
  simp [quasiC, Complex.im_sum,Complex.mul_im,hr]

end Intersective.DirectCube
