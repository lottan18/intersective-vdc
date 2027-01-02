import Intersective.PairedLocalColumn
import Intersective.PairedLocalPerturbation

/-! # Sections 7 and 8. Both orders of each perturbed pair -/
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate
namespace Intersective.Paired
variable {p : ℕ} [hp : Fact p.Prime] {h : ℤ[X]}

/-- Take the representative t in {1,…,p−1}. -/
def liftUnit (t : (ZMod p)ˣ) : ℤ_[p] := (t : ZMod p).val

@[simp] theorem reduce_liftUnit (t : (ZMod p)ˣ) : PadicInt.toZMod (liftUnit t) = t := by
  simp [liftUnit]

theorem unit_lift (t : (ZMod p)ˣ) : IsUnit (liftUnit t) := by
  rw [← residue_ne_zero_iff_unit, reduce_liftUnit]
  exact t.ne_zero

namespace Perturbation
variable (D : Perturbation h p)

def f (n : ℕ) : ℕ := (n+D.e)*D.l + D.i + D.α

def f' (n : ℕ) : ℕ := (n+D.e)*D.k + D.j + D.β

def r (n : ℕ) (t : (ZMod p)ˣ) : ℕ :=
  residue (D.z + pairOffset D.u (liftUnit t) (n+D.e) D.l) (D.f n)

def r' (n : ℕ) (t : (ZMod p)ˣ) : ℕ :=
  residue (D.w + pairOffset D.v (liftUnit t) (n+D.e) D.k) (D.f' n)

/-- Each t has two indices, depending on which progression comes first. -/
def column (n : ℕ) : Column :=
  ⟨(ZMod p)ˣ × Bool, inferInstance, inferInstance,
    fun x => if x.2 then D.r n x.1 else D.r' n x.1,
    fun x => if x.2 then D.f n else D.f' n⟩

theorem length (n : ℕ) : Fintype.card (D.column n).ι = 2*(p-1) := by
  change Fintype.card ((ZMod p)ˣ × Bool) = _
  rw [Fintype.card_prod, Fintype.card_units, ZMod.card, Fintype.card_bool, Nat.mul_comm]

theorem lower (n : ℕ) (x : (D.column n).ι) : n+1 ≤ (D.column n).f x := by
  have ha := D.ha
  have hb := D.hb
  have hk := Nat.le_mul_of_pos_right (n+D.e) (mem_Icc.mp D.hk).1
  have hl := Nat.le_mul_of_pos_right (n+D.e) (mem_Icc.mp D.hl).1
  change n+1 ≤ if (x : (ZMod p)ˣ × Bool).2 then D.f n else D.f' n
  unfold f f'
  split <;> omega

/-- The extra exponent of p is fixed at each of the finitely many
small primes. At large primes it is zero. -/
def loss : ℕ := D.e*h.natDegree + D.i + D.j + (D.α-1) + (D.β-1)

theorem upper (n : ℕ) (x : (D.column n).ι) :
    (D.column n).f x ≤ h.natDegree*(n+1) + D.loss := by
  have hk := Nat.mul_le_mul_left (n+D.e) (mem_Icc.mp D.hk).2
  have hl := Nat.mul_le_mul_left (n+D.e) (mem_Icc.mp D.hl).2
  have hd := (mem_Icc.mp D.hk).1.trans (mem_Icc.mp D.hk).2
  rw [Nat.add_mul n D.e h.natDegree] at hk hl
  rw [Nat.mul_succ, Nat.mul_comm h.natDegree n]
  change (if (x : (ZMod p)ˣ × Bool).2 then D.f n else D.f' n) ≤ _
  unfold f f' loss
  split <;> omega

theorem no_loss (hD : D.Unshifted) : D.loss = 0 := by
  obtain ⟨hi,hj,_,he,ha,hb⟩ := hD
  simp [loss,he,hi,hj,ha,hb]

def left (n : ℕ) (t : (ZMod p)ˣ) : ℤ_[p][X] :=
  progressionPairPhase h D.z D.u (liftUnit t) (n+D.e) D.l D.α

def right (n : ℕ) (t : (ZMod p)ˣ) : ℤ_[p][X] :=
  progressionPairPhase h D.w D.v (liftUnit t) (n+D.e) D.k D.β

theorem left_eq (n : ℕ) (t : (ZMod p)ˣ) (a m : ℕ) :
    quasiT h (D.r n t) (p^(D.f n)) a (p^m) = completeSum (D.left n t) a m :=
  quasiT_residue h _ (step_depth D.hu (unit_lift t) _ _ _) _ _

theorem right_eq (n : ℕ) (t : (ZMod p)ˣ) (a m : ℕ) :
    quasiT h (D.r' n t) (p^(D.f' n)) a (p^m) = completeSum (D.right n t) a m :=
  quasiT_residue h _ (step_depth D.hv (unit_lift t) _ _ _) _ _

/-- Conjugacy (7.1) and (8.1) for the integral progressions. -/
theorem conjugate {n a : ℕ} (hn : 0 < n + D.e) (ha : IsUnit (a : ℤ_[p]))
    (t : (ZMod p)ˣ) (m : ℕ) :
    quasiT h (D.r n t) (p^(D.f n)) a (p^m) =
      conj (quasiT h (D.r' n t) (p^(D.f' n)) a (p^m)) := by
  rw [D.left_eq, D.right_eq]
  exact (D.pair n hn _ (unit_lift t)).conjugate ha m

def total (n a m : ℕ) : ℂ := ∑ t, completeSum (D.left n t) a m

theorem average {n a : ℕ} (hn : 0 < n + D.e) (ha : IsUnit (a : ℤ_[p])) (m : ℕ) :
    (D.column n).average h p a m =
      (D.total n a m + conj (D.total n a m)) / (((p:ℂ)-1)*2) := by
  unfold Column.average
  rw [D.length, Nat.cast_mul, Nat.cast_sub hp.out.one_le, Nat.cast_one, Nat.cast_ofNat,
    mul_comm (2:ℂ)]
  change (∑ x : (ZMod p)ˣ × Bool, quasiT h
    (if x.2 then D.r n x.1 else D.r' n x.1)
    (p ^ (if x.2 then D.f n else D.f' n)) a (p^m)) / _ = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, sum_add_distrib]
  have hright (t : (ZMod p)ˣ) : quasiT h (D.r' n t) (p^(D.f' n)) a (p^m) =
      conj (completeSum (D.left n t) a m) := by
    rw [← D.left_eq, D.conjugate hn ha, starRingEnd_self_apply]
  simp only [hright, D.left_eq, total, map_sum]

theorem real {n a : ℕ} (hn : 0 < n + D.e) (ha : IsUnit (a : ℤ_[p])) (m : ℕ) :
    ((D.column n).average h p a m).im = 0 := by
  rw [← Complex.conj_eq_iff_im, D.average hn ha]
  simp [add_comm, map_ofNat]

theorem norm_le {n a : ℕ} (hn : 0 < n + D.e) (ha : IsUnit (a : ℤ_[p])) (m : ℕ) :
    ‖(D.column n).average h p a m‖ ≤ ‖D.total n a m‖ / ((p:ℝ)-1) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hnorm : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
    simpa using Complex.norm_of_nonneg (sub_nonneg.mpr hp1.le)
  rw [D.average hn ha, norm_div, norm_mul, hnorm, Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [Complex.norm_conj, ← mul_two, mul_div_mul_right _ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- The threshold for a full sum, with the rescaling absorbed in νₚ(c). -/
def threshold (n : ℕ) : ℕ := D.d + (n+D.e)*(D.k*D.l)

theorem full {n a m : ℕ} (hn : 0 < n + D.e) (ha : IsUnit (a : ℤ_[p]))
    (hm : m ≤ D.threshold n) : (D.column n).average h p a m = (p:ℂ)^m := by
  have ht (t : (ZMod p)ˣ) : completeSum (D.left n t) a m = (p:ℂ)^m :=
    ((D.pair n hn _ (unit_lift t)).full ha hm).1
  have he : D.total n a m = ((p:ℂ)-1)*(p:ℂ)^m := by
    simp only [total, ht, sum_const, card_univ, Fintype.card_units, ZMod.card,
      nsmul_eq_mul, Nat.cast_sub hp.out.one_le, Nat.cast_one]
  have hp1 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.out.one_lt.ne')
  rw [D.average hn ha, he, div_eq_iff (mul_ne_zero hp1 (by norm_num))]
  simp only [map_mul, map_pow, map_sub, map_one, Complex.conj_natCast]
  ring

theorem vanish {n a m : ℕ} (hn : 0 < n + D.e) (ha : IsUnit (a : ℤ_[p]))
    (hm : D.threshold n + D.s < m) : (D.column n).average h p a m = 0 := by
  have ht (t : (ZMod p)ˣ) : completeSum (D.left n t) a m = 0 :=
    ((D.pair n hn _ (unit_lift t)).vanish ha hm).1
  rw [D.average hn ha]
  simp [total,ht]

end Perturbation
end Intersective.Paired
