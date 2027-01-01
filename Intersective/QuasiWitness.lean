import Intersective.QuasiUpper

/-! # The normalized witnesses of Section 6

For a polynomial with positive leading coefficient, keep the progression
sum throughout the normalization. The lower cutoff n₀ and the constants
c₀ and c are chosen once for all sufficiently large N.
-/

noncomputable section
open Filter Polynomial Real
namespace Intersective

theorem quasiB_zero_im (h : ℤ[X]) (hi : Counting.IsIntersective h) (n₀ : ℕ)
    (V σ X H : ℝ) : (quasiB h hi n₀ V σ X H 0).im = 0 := by
  simp [quasiB, quasiSum, quasiPhase, Complex.im_sum, Complex.mul_im]

/-- The real part of the progression sum gives the nonconstant terms.
Adding ε times its value at zero and normalizing gives a witness with
constant coefficient ε/(1+ε). -/
theorem quasi_witnesses (h : ℤ[X]) (hk : 2 ≤ h.natDegree)
    (ha : 0 < h.leadingCoeff) (hi : Counting.IsIntersective h) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ c₀ c : ℝ, 0 < c₀ ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let k := h.natDegree
      let X := quasiX h N
      let V := quasiV k X
      let H := quasiH k X (log N)
      let σ := c₀ / (log N)^(1/(k:ℝ))
      let S := quasiB h hi n₀ V σ X H
      let ε := exp (-c * (log N)^(1/((k:ℝ)*(k-1))))
      (S 0).im = 0 ∧ 0 < (S 0).re ∧
      (∀ θ, -ε * (S 0).re ≤ (S θ).re) ∧ ε / (1 + ε) ≤ ε ∧
      ∃ w : ℕ → ℝ, (∀ θ, cosineSum (freqs (values h) N) id w 0 θ = (S θ).re) ∧
        let a := fun m => w m / ((1 + ε) * (S 0).re)
        Witness (values h) N (ε / (1 + ε)) a ∧
        ∀ θ, cosineSum (freqs (values h) N) id a (ε / (1 + ε)) θ =
          (ε + (S θ).re / (S 0).re) / (1 + ε) := by
  obtain ⟨n₀,hn₀,A,c₀,b,hA,hc₀,hb,harcs⟩ :=
    quasi_arcs_of_minor h hk ha hi (quasi_minor_average h hk ha hi (bourgainWeyl hk))
  obtain ⟨c,hc,hest⟩ := quasi_arc_bound (by exact_mod_cast hk : 2 ≤ (h.natDegree:ℝ))
    hA hc₀ hb
  refine ⟨n₀,hn₀,c₀,c,hc₀,hc,?_⟩
  filter_upwards [harcs,hest] with N hN he
  intro k X V H σ S ε
  obtain ⟨D,⟨w,hw⟩,hpos,harc⟩ := hN
  have hε : 0 ≤ ε := (exp_pos _).le
  have hlow (θ : ℝ) : -ε * (S 0).re ≤ (S θ).re :=
    he V X D.Vpos D.Xpos D.Vlog D.hXL hpos (harc θ)
  refine ⟨quasiB_zero_im h hi n₀ V σ X H,hpos,hlow,normalized_constant_le hε,w,hw,?_⟩
  intro a
  have h0 : 0 < cosineSum (freqs (values h) N) id w 0 0 := by
    rw [hw]
    exact hpos
  constructor
  · have hwit := normalize_witness (values h) N w ε hε h0 (fun θ => by
      rw [hw,hw]
      exact hlow θ)
    rw [hw] at hwit
    exact hwit
  · intro θ
    have hval := normalize_witness_eq (values h) N w ε h0 θ
    dsimp only at hval
    rw [hw,hw] at hval
    refine hval.trans ?_
    have hnum : ε * (S 0).re + (S θ).re = (ε + (S θ).re / (S 0).re) * (S 0).re := by
      rw [add_mul, div_mul_cancel₀ _ hpos.ne']
    rw [hnum, mul_div_mul_right _ _ hpos.ne']

end Intersective
