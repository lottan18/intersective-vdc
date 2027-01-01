import Intersective.QuasiUpperDefs
import Intersective.QuasiCRTResidue

/-!
# Section 4. Grouping dilations at a prime denominator

The calculation works unchanged for the progressions through the roots in
Section 6. When p exceeds the cutoff the complete sum is independent of
all choices of weights that sum to one.
-/
noncomputable section
open Polynomial Finset
namespace Intersective.Dilation
variable {p : ℕ} [hp : Fact p.Prime] {h : ℤ[X]}

/-- The map x ↦ r + vx permutes the residue classes for p ∤ v. -/
theorem permute {v : ℕ} (hv : ¬p ∣ v) (r : ℕ) (a : ℤ) :
    quasiT h r v a p = quasiT h 0 1 a p := by
  have hu : IsUnit (v:ZMod p) := by
    rwa [isUnit_iff_ne_zero, ne_eq,ZMod.natCast_eq_zero_iff]
  let e := hu.unit.mulLeft.trans (Equiv.addLeft (r:ZMod p))
  unfold quasiT
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [Nat.cast_zero,Nat.cast_one,one_mul,zero_add]
  rfl

private theorem multiple (hi : Counting.IsIntersective h) {v : ℕ} (hv : 0 < v)
    (hd : p ∣ v) (a : ℤ) : quasiT h (quasiResidue h hi v) v a p = (p:ℂ) := by
  let φ := ZMod.castHom hd (ZMod p)
  have he : aeval (quasiResidue h hi v : ZMod p) h = 0 := by
    rw [← map_natCast φ]
    refine (aeval_algHom_apply φ.toIntAlgHom (quasiResidue h hi v:ZMod v) h).trans ?_
    change φ (aeval (quasiResidue h hi v:ZMod v) h) = 0
    rw [quasiResidue_eval h hi hv,map_zero]
  simp [quasiT,(ZMod.natCast_eq_zero_iff _ _).mpr hd,he,ZMod.card]

/-- Any weights summing to one leave the sum unchanged when p > V. -/
theorem beyond {V : ℕ} (hpV : V < p) (w : ℕ → ℝ)
    (hw : (∑ v ∈ Icc 1 V, w v) = 1) (r : ℕ → ℕ) (a : ℤ) :
    (∑ v ∈ Icc 1 V, (w v:ℂ) * quasiT h (r v) v a p) = quasiT h 0 1 a p := by
  have he (v : ℕ) (hv : v ∈ Icc 1 V) :
      (w v:ℂ) * quasiT h (r v) v a p = (w v:ℂ) * quasiT h 0 1 a p := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hv
    exact congrArg ((w v:ℂ) * ·) (permute (fun hd => hpV.not_ge ((Nat.le_of_dvd h1 hd).trans h2)) _ _)
  rw [sum_congr rfl he, ← sum_mul,← Complex.ofReal_sum,hw,Complex.ofReal_one,one_mul]

/-- The exact formula, with the normalization by p included in quasiC. -/
theorem prime_average (hi : Counting.IsIntersective h) {V : ℕ} (hV : 0 < V)
    (σ : ℝ) (a : ℤ) :
    quasiC h hi V σ a p =
      let b := if p ≤ V then ((p:ℝ)^(-σ) : ℝ) else 0
      (b:ℂ) + (1-b) * (quasiT h 0 1 a p / p) := by
  by_cases hle : p ≤ V
  · let w := quasiWeight V σ
    let T := quasiT h 0 1 a p
    have he (v : ℕ) (hv : v ∈ Icc 1 V) :
        (quasiWeight V σ v:ℂ) * quasiT h (quasiResidue h hi v) v a p =
        (w v:ℂ)*T + if p ∣ v then (w v:ℂ)*((p:ℂ)-T) else 0 := by
      split
      next hd => rw [multiple hi (mem_Icc.mp hv).1 hd]; unfold w; ring
      next hd => rw [permute hd,add_zero]
    have hw : (∑ v ∈ Icc 1 V with p ∣ v, w v) = (p:ℝ)^(-σ) :=
      divisorWeight_sum _ _ (mem_Icc.mpr ⟨hp.out.one_le,hle⟩)
    have hs : ∑ v ∈ Icc 1 V, w v = 1 := quasiWeight_one hV σ
    simp only [quasiC,ite_eq_left hle]
    rw [sum_congr rfl he, sum_add_distrib,← sum_filter,
      ← sum_mul,← sum_mul,← Complex.ofReal_sum,← Complex.ofReal_sum, hw,hs]
    unfold T
    rw [Complex.ofReal_one]
    have hp0 : (p:ℂ) ≠ 0 := NeZero.ne _
    field_simp
    ring
  · simp only [quasiC,ite_eq_right hle,
      beyond (h:=h) (lt_of_not_ge hle) _ (quasiWeight_one hV σ),Complex.ofReal_zero,
      sub_zero,one_mul,zero_add]

/-- As soon as the cutoff reaches p, the strictly positive weight p^(-σ)
changes the original sum unless that sum was already p. -/
theorem unchanged_iff (hi : Counting.IsIntersective h) {V : ℕ} (hV : 0 < V)
    (σ : ℝ) (a : ℤ) {c : ℂ} (he : quasiT h 0 1 a p / p = c) (hc : c ≠ 1) :
    quasiC h hi V σ a p = c ↔ V < p := by
  rw [prime_average hi hV,he]
  by_cases hpV : p ≤ V
  · simp only [ite_eq_left hpV,not_lt_of_ge hpV,iff_false]
    have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hn : (((p:ℝ)^(-σ):ℝ):ℂ) ≠ 0 := by positivity
    intro heq
    apply mul_ne_zero hn (sub_ne_zero.mpr hc)
    linear_combination -heq
  · simp [hpV,lt_of_not_ge hpV]

end Intersective.Dilation
