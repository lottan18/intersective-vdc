import Intersective.SmallComplete

/-! # The closed sector before truncation

The exact product for q ≤ V has no error term. This is the
small-denominator case of the sector estimate in Section 5.
-/
noncomputable section
open Real Finset Polynomial
namespace Intersective

theorem QuasiRange.small_sector {h : ℤ[X]} {A c₀ L b : ℝ}
    (H : QuasiRange h.natDegree A c₀ L b) (hi : Counting.IsIntersective h)
    (hCN : ChenNechaev h.natDegree A) {V q : ℕ} [NeZero q] {a : ℤ}
    (hcop : a.natAbs.Coprime q) (hv : q ≤ V) (hQ : (q:ℝ) ≤ quasiQ h.natDegree L) :
    quasiC h hi V (c₀ / L ^ (1/(h.natDegree:ℝ))) a q ∈ quarterSector := by
  classical
  let k := h.natDegree
  let σ := c₀ / L ^ (1/(k:ℝ))
  obtain ⟨J,S,hl,hcrt⟩ := quasiT_factors H.hk hi H.hC hCN hcop
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  let z (p : ℕ) := quasiStar p (J p) (S p) σ
  have hf := small_complete hq hv σ
    (fun v => quasiT h (quasiResidue h hi v) v a q) (fun i => S i.val)
    (fun v hv => (hcrt v hv).trans (prod_attach _ _).symm)
    (fun i j hj => (hl i.val i.property).2.1.stable j ((hl i.val i.property).1.trans hj))
  have he : quasiC h hi V σ a q = (∏ p ∈ q.primeFactors, z p) / (q:ℂ) := by
    unfold quasiC
    rw [hf, ← prod_attach q.primeFactors z]
    apply congrArg (· / (q:ℂ))
    refine prod_congr rfl ?_
    intro i _
    exact
      star_stable (hl i.val i.property).2.1.stable (hl i.val i.property).1 i.val σ
  rw [he]
  have hA := quasiA_nonneg (by exact_mod_cast H.hk : 2 ≤ (k:ℝ)) H.hC
  have hu := H.sigma.2.trans H.hu
  have hdisk : quasiA k A * σ * (4 * k) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.sigma.2 hA)
      (by positivity : (0:ℝ) ≤ 4*k)).trans H.disk
  exact quarter_div (small_denominator hq H.hk hA (le_trans (by norm_num) H.hL)
    H.hc H.hu H.angle rfl H.hQ H.hQL hQ z
    (fun p hp => (hl p hp).2.1.angle H.sigma.1.le hu hdisk)) hq

end Intersective
