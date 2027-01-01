import Intersective.CircleMinimum
import Intersective.ValueCount

/-! # Sections 5 and 6. Normalization and the quasipolynomial upper bound

The analytic and arithmetic inputs are isolated in QuasiInputs.
All complete sums here are divided by their denominator q.
-/
noncomputable section
open Filter Polynomial Finset Real
namespace Intersective

def QuasiBound (h : ℤ[X]) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, delta (values h) N ≤
    Real.exp (-c * Real.log N ^ ((1:ℝ) / ((h.natDegree:ℝ) * ((h.natDegree:ℝ)-1))))

/-- Normalizing the cosine polynomial divides all its nonconstant coefficients
by the same number. The equality holds at every real phase. -/
theorem normalize_witness_eq (F : Set ℤ) (N : ℕ) (b : ℕ → ℝ) (ε : ℝ)
    (h0 : 0 < cosineSum (freqs F N) id b 0 0) (x : ℝ) :
    let B := cosineSum (freqs F N) id b 0
    cosineSum (freqs F N) id (fun n => b n / ((1 + ε) * B 0)) (ε / (1 + ε)) x =
      (ε * B 0 + B x) / ((1 + ε) * B 0) := by
  intro B
  have hpos : 0 < B 0 := h0
  rw [add_div, mul_div_mul_right _ _ hpos.ne']
  unfold B cosineSum
  simp only [zero_add, div_mul_eq_mul_div, sum_div]

/-- The witness in the proof of the circle-method criterion. Frequencies
with the same magnitude have already been collected into b. -/
theorem normalize_witness (F : Set ℤ) (N : ℕ) (b : ℕ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (h0 : 0 < cosineSum (freqs F N) id b 0 0)
    (hb : ∀ x, -ε * cosineSum (freqs F N) id b 0 0 ≤ cosineSum (freqs F N) id b 0 x) :
    Witness F N (ε / (1 + ε))
      (fun n => b n / ((1 + ε) * cosineSum (freqs F N) id b 0 0)) := by
  have h1 : 0 < 1 + ε := by positivity
  constructor
  · intro x
    rw [normalize_witness_eq F N b ε h0]
    exact div_nonneg (by linarith [hb x]) (by positivity)
  · rw [normalize_witness_eq F N b ε h0]
    field_simp
    ring

theorem normalized_constant_le {ε : ℝ} (hε : 0 ≤ ε) : ε / (1 + ε) ≤ ε := by
  rw [div_le_iff₀ (by positivity : 0 < 1 + ε)]
  nlinarith [sq_nonneg ε]

theorem normalized_delta (F : Set ℤ) (N : ℕ) (b : ℕ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (h0 : 0 < cosineSum (freqs F N) id b 0 0)
    (hb : ∀ x, -ε * cosineSum (freqs F N) id b 0 0 ≤ cosineSum (freqs F N) id b 0 x) :
    delta F N ≤ ε := by
  let P := cosineSum (freqs F N) id b 0
  obtain ⟨E,hE,hw,-⟩ := SectionFive.witness_minimum F N b h0
  have hmax : E ≤ ε * P 0 :=
    hE.2 ⟨mul_nonneg hε h0.le,fun θ => by rw [← neg_mul]; exact hb θ⟩
  have hmin : 0 ≤ E := hE.1.1
  refine (delta_le hw).trans ((div_le_iff₀ (add_pos_of_nonneg_of_pos hmin h0)).mpr ?_)
  rw [mul_add]
  exact hmax.trans (le_add_of_nonneg_left (mul_nonneg hε hmin))

/-- Minor arc estimate or major arc approximation at a given point.
On a major arc C and Cstar denote the normalized complete sums, J the
integral, and z the point in the closed sector furnished by §6. -/
def QuasiArc (A E Verror Qerror B₀ Bx : ℝ) : Prop :=
  -(A * E) * B₀ ≤ Bx ∨
    ∃ C Cstar J z : ℂ,
      (C * J).re - A * E * B₀ ≤ Bx ∧ ‖J‖ ≤ A * B₀ ∧ |J.im| ≤ J.re ∧
      ‖C - Cstar‖ ≤ Verror ∧ ‖Cstar - z‖ ≤ A * Qerror ∧ |z.im| ≤ z.re

/-- The triangle inequality and the sector criterion. -/
theorem quasi_arc_lower {A E Verror Qerror B₀ Bx : ℝ}
    (hA : 0 < A) (hB : 0 < B₀) (hV : 0 ≤ Verror) (hQ : 0 ≤ Qerror)
    (harc : QuasiArc A E Verror Qerror B₀ Bx) :
    -(A * (Verror + A * Qerror + E)) * B₀ ≤ Bx := by
  have hpos : 0 ≤ A * (Verror + A * Qerror) * B₀ := by positivity
  rcases harc with hm | ⟨C,Cstar,J,z,hmain,hJ,harg,ht,hsec,hz⟩
  · linarith
  have hzJ : 0 ≤ (z * J).re := by
    rw [Complex.mul_re, sub_nonneg]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hz harg (abs_nonneg _) ((abs_nonneg _).trans hz))
  have hc : ‖C - z‖ ≤ Verror + A * Qerror := by
    rw [← dist_eq_norm]
    exact (dist_triangle C Cstar z).trans (by simp only [dist_eq_norm]; exact add_le_add ht hsec)
  have hneg := (neg_le_abs ((C - z) * J).re).trans ((Complex.abs_re_le_norm _).trans
    ((norm_mul (C - z) J).le.trans (mul_le_mul hc hJ (norm_nonneg _) (by positivity))))
  rw [sub_mul, Complex.sub_re] at hneg
  linarith

/-- The hypotheses still needed from the progression construction, the
circle estimates, the sector lemma and the truncated product estimate.
The two cutoff inequalities encode log V, log X ≫ log N. -/
def QuasiInputs (h : ℤ[X]) : Prop :=
  ∃ A c₀ b : ℝ, 0 < A ∧ 0 < c₀ ∧ 0 < b ∧ ∀ᶠ N : ℕ in atTop,
    let k := (h.natDegree : ℝ)
    let L := Real.log N
    let Q := Real.exp (L ^ (1 / (k - 1)))
    let σ := c₀ / L ^ (1 / k)
    ∃ V X : ℝ, 0 < V ∧ 0 < X ∧ b * L ≤ Real.log V ∧ b * L ≤ Real.log X ∧
    ∃ a : ℕ → ℝ, let B := cosineSum (freqs (values h) N) id a 0
    0 < B 0 ∧ ∀ x : ℝ, QuasiArc A (X ^ (-(1 / (8 * k^2))))
      (V ^ (-(σ / 2))) (Q ^ (-(σ / (2 * k)))) (B 0) (B x)

theorem quasi_exponent {k L : ℝ} (hk : 2 ≤ k) (hL : 1 ≤ L) :
    L ^ (1 / (k - 1)) / L ^ (1 / k) = L ^ (1 / (k * (k - 1))) := by
  rw [← Real.rpow_sub (by linarith : 0 < L)]
  congr 1
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  field_simp
  ring

/-- Comparing the three errors with a single exponential. -/
private theorem quasi_errors {k L V X b c₀ d : ℝ} (hk : 2 ≤ k) (hL : 1 ≤ L)
    (hb : 0 < b) (hc : 0 < c₀) (hV : 0 < V) (hX : 0 < X)
    (hv : b * L ≤ Real.log V) (hx : b * L ≤ Real.log X)
    (dv : d ≤ b * c₀ / 2) (dq : d ≤ c₀ / (2*k)) (dx : d ≤ b / (8*k^2)) :
    let σ := c₀ / L ^ (1 / k)
    let Q := Real.exp (L ^ (1 / (k - 1)))
    let U := Real.exp (-d * L ^ (1 / (k * (k - 1))))
    V ^ (-(σ / 2)) ≤ U ∧ Q ^ (-(σ / (2 * k))) ≤ U ∧ X ^ (-(1 / (8*k^2))) ≤ U := by
  have hk0 : 0 < k := by linarith
  have hL0 : 0 < L := by linarith
  have hpow : L ^ (1 / (k - 1)) ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL
      (show 1 / (k - 1) ≤ 1 by rw [div_le_iff₀ (by linarith : 0 < k - 1)]; linarith)
  have hsmall : L ^ (1 / (k * (k - 1))) ≤ L := by
    rw [← quasi_exponent hk hL]
    exact (div_le_self (by positivity) (Real.one_le_rpow hL (by positivity))).trans hpow
  have hα : 0 ≤ L ^ (1 / (k * (k - 1))) := by positivity
  dsimp only
  rw [Real.rpow_def_of_pos hV, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    Real.rpow_def_of_pos hX, Real.exp_le_exp, Real.exp_le_exp, Real.exp_le_exp]
  simp only [mul_neg, neg_mul, neg_le_neg_iff]
  refine ⟨?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right dv hα).trans ?_
    rw [← quasi_exponent hk hL]
    calc
      _ = (b * L ^ (1 / (k - 1))) * (c₀ / L ^ (1 / k) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hpow hb.le).trans hv) (by positivity)
  · refine (mul_le_mul_of_nonneg_right dq hα).trans ?_
    rw [← quasi_exponent hk hL]
    exact le_of_eq (by ring)
  · refine (mul_le_mul_of_nonneg_right dx hα).trans ?_
    calc
      _ = (b * L ^ (1 / (k * (k - 1)))) * (1 / (8*k^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hsmall hb.le).trans hx) (by positivity)

/-- The same exponential error works for all phases and all choices of
the cutoffs satisfying the two logarithmic lower bounds. -/
theorem quasi_arc_bound {k A c₀ b : ℝ} (hk2 : 2 ≤ k)
    (hA : 0 < A) (hc : 0 < c₀) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let L := Real.log N
      let Q := Real.exp (L ^ (1 / (k - 1)))
      let σ := c₀ / L ^ (1 / k)
      ∀ V X : ℝ, 0 < V → 0 < X → b * L ≤ Real.log V → b * L ≤ Real.log X →
      ∀ {B₀ Bx : ℝ}, 0 < B₀ →
        QuasiArc A (X ^ (-(1 / (8 * k^2)))) (V ^ (-(σ / 2))) (Q ^ (-(σ / (2 * k)))) B₀ Bx →
        -Real.exp (-c * L ^ (1 / (k * (k - 1)))) * B₀ ≤ Bx := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  let d := min (b*c₀ / 2) (min (c₀ / (2*k)) (b / (8*k^2)))
  have hd : 0 < d := by unfold d; positivity
  let α := 1 / (k * (k - 1))
  have ha : 0 < α := by unfold α; positivity
  let C := A * (2 + A)
  have hC : 0 < C := by unfold C; positivity
  have hl : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => Real.log N ^ α) atTop atTop :=
    (tendsto_rpow_atTop ha).comp hl
  refine ⟨d / 2, by positivity, ?_⟩
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (Real.log C / (d / 2)))] with N hL hlarge
  intro L Q σ V X hV hX hv hx B₀ Bx h0 hpoint
  let U := Real.exp (-d * L ^ α)
  have hU : 0 < U := Real.exp_pos _
  obtain ⟨heV,heQ,heX⟩ := quasi_errors (d := d) hk2 hL hb hc hV hX hv hx
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
  have hQ : 0 < Q := Real.exp_pos _
  refine le_trans ?_ (quasi_arc_lower hA h0 (by positivity) (by positivity) hpoint)
  apply mul_le_mul_of_nonneg_right _ h0.le
  apply neg_le_neg
  refine le_trans (b := C * U) ?_ ?_
  · change A * (_ + A * _ + _) ≤ A * (2 + A) * U
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA.le
    exact (add_le_add (add_le_add heV (mul_le_mul_of_nonneg_left heQ hA.le)) heX).trans
      (by unfold U α L; ring_nf; exact le_rfl)
  · change C * Real.exp (-d * L ^ α) ≤ Real.exp (-(d / 2) * L ^ α)
    conv_lhs => arg 1; rw [← Real.exp_log hC]
    rw [← Real.exp_add, Real.exp_le_exp]
    have hl' : Real.log C ≤ L ^ α * (d / 2) :=
      (div_le_iff₀ (by positivity : 0 < d / 2)).mp hlarge
    linarith

theorem quasi_bound (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (inputs : QuasiInputs h) :
    QuasiBound h := by
  obtain ⟨A,c₀,b,hA,hc,hb,hin⟩ := inputs
  obtain ⟨c,hc',hest⟩ := quasi_arc_bound (by exact_mod_cast hk : 2 ≤ (h.natDegree : ℝ))
    hA hc hb
  refine ⟨c,hc',?_⟩
  filter_upwards [hin,hest] with N hN he
  obtain ⟨V,X,hV,hX,hv,hx,a,h0,hpoint⟩ := hN
  exact normalized_delta (values h) N a _ (Real.exp_pos _).le h0
    (fun x => he V X hV hX hv hx h0 (hpoint x))

end Intersective
