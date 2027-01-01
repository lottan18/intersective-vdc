import Intersective.SeriesExpansion
import Mathlib.RingTheory.PowerSeries.Evaluation

/-!
# Introduction. Evaluating the paths of (1.2) on pℤₚ

Every series over ℤₚ converges on pℤₚ. After factoring off its initial
power of t, the remaining constant dominates the rest for small t.
-/

noncomputable section
open Polynomial Filter PadicInt
open scoped Topology
namespace Intersective.SeriesEvaluation
variable {p : ℕ} [Fact p.Prime]

/-- The balls about zero in ℤₚ are ideals. -/
private theorem linear : IsLinearTopology ℤ_[p] ℤ_[p] := by
  constructor
  refine ⟨fun S => ⟨fun h => ?_,fun ⟨I,hi,hs⟩ => mem_of_superset hi hs⟩⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let I : Ideal ℤ_[p] := {
    carrier := {x | ‖x‖ < r}
    zero_mem' := by simpa using hr
    add_mem' := fun {x y} hx hy =>
      lt_of_le_of_lt (nonarchimedean x y) (max_lt hx hy)
    smul_mem' := fun a x hx => by
      change ‖a * x‖ < r
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hx }
  have he : (I : Set ℤ_[p]) = Metric.ball (0 : ℤ_[p]) r := by
    ext x
    simp [I,Metric.mem_ball]
  exact ⟨I,by rw [he]; exact Metric.ball_mem_nhds _ hr,by rw [he]; exact hs⟩

attribute [local instance] linear

theorem hasEval {t : ℤ_[p]} (ht : (p:ℤ_[p]) ∣ t) : PowerSeries.HasEval t :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((norm_lt_one_iff_dvd _).mpr ht)

/-- Evaluation at any point in pℤₚ. -/
def atPoint {t : ℤ_[p]} (ht : (p:ℤ_[p]) ∣ t) : PowerSeries ℤ_[p] →+* ℤ_[p] :=
  PowerSeries.eval₂Hom (φ := RingHom.id _) continuous_id (hasEval ht)

variable {t : ℤ_[p]} (ht : (p:ℤ_[p]) ∣ t)

theorem converges (f : PowerSeries ℤ_[p]) :
    HasSum (fun n : ℕ => PowerSeries.coeff n f * t^n) (atPoint ht f) := by
  rw [atPoint, PowerSeries.coe_eval₂Hom]
  exact PowerSeries.hasSum_eval₂ (φ := RingHom.id _) continuous_id (hasEval ht) f

@[simp] theorem atPoint_X : atPoint ht PowerSeries.X = t := by
  rw [atPoint, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

@[simp] theorem atPoint_C (x : ℤ_[p]) : atPoint ht (PowerSeries.C x) = x := by
  rw [atPoint, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]; rfl

/-- Evaluation is congruent to the constant coefficient modulo t. -/
theorem expansion (f : PowerSeries ℤ_[p]) :
    ∃ y : ℤ_[p], atPoint ht f = PowerSeries.constantCoeff f + t*y := by
  let c := PowerSeries.constantCoeff f
  have hd : PowerSeries.X ∣ f - PowerSeries.C c := by
    rw [PowerSeries.X_dvd_iff]
    simp [c]
  obtain ⟨P,hP⟩ := hd
  refine ⟨atPoint ht P,?_⟩
  have he := congrArg (atPoint ht) hP
  rw [map_sub, atPoint_C, map_mul, atPoint_X] at he
  exact (sub_eq_iff_eq_add'.mp he)

theorem nonzero_constant {f : PowerSeries ℤ_[p]} (h : ‖t‖ < ‖PowerSeries.constantCoeff f‖) :
    atPoint ht f ≠ 0 := by
  obtain ⟨y,hy⟩ := expansion ht f
  intro hz
  rw [hz] at hy
  have ht' : ‖t*y‖ ≤ ‖t‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  rw [eq_neg_of_add_eq_zero_left hy.symm, norm_neg] at h
  exact h.not_ge ht'

/-- A nonzero series cannot vanish at sufficiently small nonzero t. -/
theorem nonvanishing {f : PowerSeries ℤ_[p]} (hf : f ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {t : ℤ_[p]} (ht : (p:ℤ_[p]) ∣ t),
      t ≠ 0 → ‖t‖ < ε → atPoint ht f ≠ 0 := by
  have hc := PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hf
  refine ⟨_,norm_pos_iff.mpr hc,fun {t} ht ht0 hte => ?_⟩
  have he : PowerSeries.X^f.order.toNat * f.divXPowOrder = f :=
    PowerSeries.X_pow_order_mul_divXPowOrder
  rw [← he,map_mul,map_pow,atPoint_X]
  exact mul_ne_zero (pow_ne_zero _ ht0) (nonzero_constant ht hte)

end Intersective.SeriesEvaluation
