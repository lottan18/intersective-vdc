import Intersective.PairedDefs
import Intersective.ProgressionPairs
import Intersective.PairCounts
import Intersective.ProgressionDepth

/-! # The local columns at a root and on the pair curve -/

noncomputable section
open Polynomial Finset
namespace Intersective.Paired

variable {p : ℕ} [hp : Fact p.Prime] {h : ℤ[X]}

def Column.average (C : Column) (h : ℤ[X]) (p : ℕ) [Fact p.Prime] (a m : ℕ) : ℂ :=
  (∑ i : C.ι, quasiT h (C.r i) (p ^ C.f i) a (p^m)) / Fintype.card C.ι

theorem S_average (h : ℤ[X]) (F : Family) (p : ℕ) [Fact p.Prime] (a m j : ℕ) :
    S h F p a m j = (F p j).average h p a m := rfl

/-- Realize the p-adic center by its least nonnegative residue. -/
def residue (z : ℤ_[p]) (f : ℕ) : ℕ := (PadicInt.toZModPow f z).val

theorem residue_dvd (z : ℤ_[p]) (f : ℕ) :
    (p : ℤ_[p])^f ∣ (residue z f : ℤ_[p]) - z := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, map_natCast, residue, ZMod.natCast_zmod_val, sub_self]

theorem quasiT_progression (h : ℤ[X]) (r f a m : ℕ) :
    quasiT h r (p^f) a (p^m) =
      completeSum (progression h (r : ℤ_[p]) ((p:ℤ_[p])^f)) a m := by
  unfold quasiT completeSum
  refine sum_congr rfl fun x _ => ?_
  rw [progression_eval, map_natCast, map_natCast, map_pow, map_natCast,
    Int.cast_natCast, Nat.cast_pow]

/-- A unit multiple of the step gives the same complete sum. -/
theorem quasiT_residue (h : ℤ[X]) (z : ℤ_[p]) {w : ℤ_[p]} {f : ℕ}
    (hw : HasDepth w f) (a m : ℕ) :
    quasiT h (residue z f) (p^f) a (p^m) =
      completeSum (progression h z w) a m := by
  obtain ⟨u,hu,hwu⟩ := hw
  rw [quasiT_progression, hwu, translate_progression h z _ _ _ _ _ hu (residue_dvd z f)]

def single (r f : ℕ) : Column :=
  ⟨Unit, inferInstance, inferInstance, fun _ => r, fun _ => f⟩

theorem single_average (h : ℤ[X]) (r f a m : ℕ) :
    (single r f).average h p a m = quasiT h r (p^f) a (p^m) := by
  change (∑ _ : Unit, quasiT h r (p^f) a (p^m)) / (Fintype.card Unit : ℂ) = _
  simp

/-- At a bad prime, take the same progression twice with a single index. -/
def atRoot (z : ℤ_[p]) (j : ℕ) : Column := single (residue z j) j

theorem atRoot_average (h : ℤ[X]) (z : ℤ_[p]) (j a m : ℕ) :
    (atRoot z j).average h p a m =
      completeSum (progression h z ((p : ℤ_[p])^j)) a m := by
  rw [atRoot, single_average, quasiT_residue h z (HasDepth.of_pow j)]

/-- For the curve h(X) + h(Y) = 0, the set Cₚ itself counts both orders. -/
def onCurve (h : ℤ[X]) (p : ℕ) [Fact p.Prime]
    (hne : (pairSet (h.map (algebraMap ℤ (ZMod p)))).Nonempty) : Column :=
  ⟨↥(pairSet (h.map (algebraMap ℤ (ZMod p)))), inferInstance, hne.to_subtype,
    fun z => z.val.1.val, fun _ => 1⟩

theorem onCurve_average {a m : ℕ} (ha : IsUnit (a : ℤ_[p])) (hm : 0 < m)
    (hne : (pairSet (h.map (algebraMap ℤ (ZMod p)))).Nonempty) :
    (onCurve h p hne).average h p a m =
      if m = 1 then (p : ℂ) * pairAverage (h.map (algebraMap ℤ (ZMod p))) (a : ZMod p)
        else 0 := by
  let H := h.map (algebraMap ℤ (ZMod p))
  change (∑ z : pairSet H, quasiT h z.val.1.val (p^1) a (p^m)) /
    (Fintype.card ↥(pairSet H) : ℂ) = _
  rw [sum_coe_sort (pairSet H) (fun z => quasiT h z.1.val (p^1) a (p^m)),
    Fintype.card_coe]
  simp_rw [quasiT_progression, pow_one]
  simpa only [map_natCast] using case_four_average h ha m hm

theorem onCurve_real {a m : ℕ} (ha : IsUnit (a : ℤ_[p])) (hm : 0 < m)
    (hne : (pairSet (h.map (algebraMap ℤ (ZMod p)))).Nonempty) :
    ((onCurve h p hne).average h p a m).im = 0 := by
  rw [onCurve_average ha hm]
  split <;> simp [Complex.mul_im, pairAverage_im]

theorem onCurve_bound {a m : ℕ} (ha : IsUnit (a : ℤ_[p])) (hm : 0 < m)
    (hne : (pairSet (h.map (algebraMap ℤ (ZMod p)))).Nonempty)
    (hb : ∀ t : ZMod p, t ≠ 0 →
      ‖pairAverage (h.map (algebraMap ℤ (ZMod p))) t‖ ≤
        12 * (h.natDegree : ℝ)^2 / Real.sqrt p) :
    ‖(onCurve h p hne).average h p a m‖ ≤
      (12 * (h.natDegree : ℝ)^2 / Real.sqrt p) * (p:ℝ)^m := by
  rw [onCurve_average ha hm]
  split
  next he =>
    have hne' : (a : ZMod p) ≠ 0 := by
      rw [← map_natCast (PadicInt.toZMod (p := p)), residue_ne_zero_iff_unit]
      exact ha
    rw [he,pow_one,norm_mul,Complex.norm_natCast,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _ hne') (by positivity)
  next =>
    rw [norm_zero]
    positivity

end Intersective.Paired
