import Intersective.QuasiLocal
import Intersective.QuasiReduction

/-! # Section 6 and Section 7, Case 1. The progression at a p-adic root

The local content is the minimum valuation over the support, so zero
coefficients need no valuation convention. Both the ordinary and shifted
progressions use the same Chen–Nechaev input.
-/

noncomputable section
open Polynomial Finset PadicInt
namespace Intersective

/-- Chen–Nechaev for primitive nonconstant coefficients. All coefficients
of G enter the sum only via their reductions modulo the indicated power. -/
def ChenNechaev (k : ℕ) (A : ℝ) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (a : ℤ_[p]), IsUnit a → ∀ m : ℕ, 0 < m →
    ∀ G : ℤ_[p][X], G.natDegree ≤ k → (∃ i, 0 < i ∧ IsUnit (G.coeff i)) →
      ‖completeSum G a m‖ ≤ A * (p : ℝ) ^ ((m : ℝ) * (1 - 1/(k : ℝ)))

variable {p : ℕ} [Fact p.Prime] {h : ℤ[X]}

/-- The translated polynomial after scaling its argument by v. -/
theorem progression_comp (h : ℤ[X]) (z v : ℤ_[p]) :
    progression h z v = (aeval (C z + X) h).comp (C v * X) := by
  let φ : ℤ_[p][X] →ₐ[ℤ_[p]] ℤ_[p][X] := aeval (C v * X)
  have he : aeval (φ (C z + X)) h = φ (aeval (C z + X) h) :=
    aeval_algHom_apply φ.toRingHom.toIntAlgHom _ _
  rw [show φ (C z + X) = C z + C v * X by simp [φ]] at he
  exact he

/-- Equation (pjexpansion), coefficient by coefficient. -/
theorem progression_coeff (h : ℤ[X]) (z : ℤ_[p]) (j i : ℕ) :
    (progression h z ((p : ℤ_[p])^j)).coeff i =
      aeval z (hasseDeriv i h) * (p : ℤ_[p])^(i*j) := by
  rw [progression_comp, comp_C_mul_X_coeff, translated_coeff, Nat.mul_comm i j, pow_mul]

private theorem progression_leading (h : ℤ[X]) (z : ℤ_[p]) (j : ℕ) :
    (progression h z ((p : ℤ_[p])^j)).coeff h.natDegree =
      (h.leadingCoeff : ℤ_[p]) * (p : ℤ_[p])^(h.natDegree*j) := by
  rw [progression_coeff, hasseDeriv_natDegree_eq_C, aeval_C]
  rfl

private theorem progression_ne_zero (hn : h ≠ 0) (z : ℤ_[p]) (j : ℕ) :
    progression h z ((p : ℤ_[p])^j) ≠ 0 := by
  intro he
  have hc := progression_leading h z j
  rw [he, coeff_zero] at hc
  exact (mul_ne_zero (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn))
    (pow_ne_zero _ (NeZero.ne (p : ℤ_[p])))) hc.symm

private theorem progression_degree (h : ℤ[X]) (z : ℤ_[p]) (j : ℕ) :
    (progression h z ((p : ℤ_[p])^j)).natDegree ≤ h.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [progression_coeff, hasseDeriv_eq_zero_of_lt_natDegree h i hi, map_zero, zero_mul]

private theorem progression_zero {z : ℤ_[p]} (hz : aeval z h = 0) (j : ℕ) :
    (progression h z ((p : ℤ_[p])^j)).coeff 0 = 0 := by
  simp [progression_coeff, hz]

/-- t is the minimum valuation of a coefficient of F. -/
private def ContentAt (F : ℤ_[p][X]) (t : ℕ) : Prop :=
  (∀ s : ℕ, C ((p : ℤ_[p])^s) ∣ F ↔ s ≤ t) ∧
    ∃ G : ℤ_[p][X], F = C ((p : ℤ_[p])^t) * G ∧
      ∃ i, 0 < i ∧ IsUnit (G.coeff i)

private theorem content_exists {F : ℤ_[p][X]} (hn : F ≠ 0) (h0 : F.coeff 0 = 0) :
    ∃ t, ContentAt F t := by
  obtain ⟨i,hi,hmin⟩ := F.support.exists_min_image
    (fun i => (F.coeff i).valuation) (support_nonempty.mpr hn)
  let t := (F.coeff i).valuation
  have hni := mem_support_iff.mp hi
  have hi0 : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact hni h0)
  have ht (s : ℕ) : C ((p : ℤ_[p])^s) ∣ F ↔ s ≤ t := by
    rw [C_dvd_iff_dvd_coeff]
    constructor
    · intro hx
      rw [← mem_span_pow_iff_le_valuation _ hni, Ideal.mem_span_singleton]
      exact hx i
    · intro hs j
      by_cases hj : F.coeff j = 0
      · rw [hj]; exact dvd_zero _
      rw [← Ideal.mem_span_singleton, mem_span_pow_iff_le_valuation _ hj]
      exact hs.trans (hmin j (mem_support_iff.mpr hj))
  obtain ⟨G,hG⟩ := (ht t).mpr le_rfl
  refine ⟨t,ht,G,hG,i,hi0,?_⟩
  by_contra hbad
  obtain ⟨w,hw⟩ := (norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hbad)
  have hd : (p : ℤ_[p])^(t+1) ∣ F.coeff i :=
    ⟨w, by rw [hG, coeff_C_mul, hw, pow_succ, mul_assoc]⟩
  rw [← Ideal.mem_span_singleton, mem_span_pow_iff_le_valuation _ hni] at hd
  exact (Nat.not_succ_le_self t) hd

private theorem content_step {z : ℤ_[p]} (hz : aeval z h = 0)
    (t : ℕ → ℕ) (ht : ∀ j, ContentAt (progression h z ((p : ℤ_[p])^j)) (t j)) (j : ℕ) :
    t j + 1 ≤ t (j+1) := by
  apply ((ht (j+1)).1 _).mp
  rw [C_dvd_iff_dvd_coeff]
  intro i
  by_cases hi : i = 0
  · rw [hi, progression_zero hz]; exact dvd_zero _
  have hd := (C_dvd_iff_dvd_coeff _ _).mp (((ht j).1 (t j)).mpr le_rfl) i
  rw [progression_coeff] at hd
  rw [progression_coeff, Nat.mul_succ, pow_add _ (i*j), ← mul_assoc, pow_succ]
  exact mul_dvd_mul hd (dvd_pow_self _ hi)

/-- Divisibility of all coefficients implies the needed divisibility
of the leading coefficient, over the ordinary integers. -/
private theorem leading_divisibility {j m : ℕ} {z : ℤ_[p]}
    (hd : C ((p : ℤ_[p])^m) ∣ progression h z ((p : ℤ_[p])^j)) :
    p ^ m ∣ h.leadingCoeff.natAbs * p ^ (h.natDegree * j) := by
  have hc := (C_dvd_iff_dvd_coeff _ _).mp hd h.natDegree
  rw [progression_leading] at hc
  have he : (p : ℤ)^m ∣ h.leadingCoeff * (p : ℤ)^(h.natDegree*j) := by
    rw [← PadicInt.pow_p_dvd_int_iff (p := p)]
    simpa using hc
  simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr he

/-- The unshifted progression has b = 0. The bad-prime progression of
Section 7 has b = 1. -/
theorem shifted_progression {A : ℝ} (hk : 2 ≤ h.natDegree) (hA : 0 ≤ A)
    (hCN : ChenNechaev h.natDegree A) {z a : ℤ_[p]} (hz : aeval z h = 0)
    (ha : IsUnit a) (b m : ℕ) :
    ∃ J ≤ m, QuasiLocal (h.natDegree : ℝ) A p m J
        (fun j => completeSum (progression h z ((p : ℤ_[p])^(j+b))) a m) ∧
      p ^ m ∣ h.leadingCoeff.natAbs * p ^ (h.natDegree * (J+b)) := by
  have hn : h ≠ 0 := by rintro rfl; simp at hk
  choose t ht using fun j => content_exists (progression_ne_zero hn z j) (progression_zero hz j)
  have htstep := content_step hz t ht
  have hmono : StrictMono t := strictMono_nat_of_lt_succ htstep
  have hlo (j : ℕ) : j ≤ t j := by
    induction j with
    | zero => omega
    | succ j ih => exact (Nat.succ_le_succ ih).trans (htstep j)
  have hm : ∃ j, m ≤ t (j+b) := ⟨m,(Nat.le_add_right m b).trans (hlo _)⟩
  let J := Nat.find hm
  have hJ : m ≤ t (J+b) := Nat.find_spec hm
  have hj (j : ℕ) (hj : j < J) : t (j+b) < m := lt_of_not_ge (Nat.find_min hm hj)
  refine ⟨J,Nat.find_min' hm ((Nat.le_add_right m b).trans (hlo _)),?_,
    leading_divisibility (((ht _).1 _).mpr hJ)⟩
  refine ⟨by exact_mod_cast hk, hA, Fact.out, ⟨fun j => t (j+b),hj,?_,?_⟩,?_⟩
  · intro j _
    simpa only [Nat.succ_add] using htstep (j+b)
  · intro j hj'
    dsimp only
    obtain ⟨G,hG,hunit⟩ := (ht (j+b)).2
    have hdeg := progression_degree h z (j+b)
    rw [hG, natDegree_C_mul (pow_ne_zero _ (NeZero.ne (p : ℤ_[p])))] at hdeg
    have hlt := hj j hj'
    have hbound := hCN a ha _ (Nat.sub_pos_of_lt hlt) G hdeg hunit
    rw [hG, completeSum_extract G a hlt.le, norm_mul, norm_pow, Complex.norm_natCast]
    rw [Nat.cast_sub hlt.le] at hbound
    refine (mul_le_mul_of_nonneg_left hbound (by positivity :
      0 ≤ (p : ℝ)^t (j+b))).trans ?_
    exact le_of_eq (by ring)
  · intro j hj'
    obtain ⟨G,hG,_⟩ := (ht (j+b)).2
    rw [hG]
    exact completeSum_constant G a (hJ.trans (hmono.monotone (Nat.add_le_add_right hj' _)))

/-- Section 6. The least cutoff is at most the exponent of the modulus. -/
theorem quasi_progression {A : ℝ} (hk : 2 ≤ h.natDegree) (hA : 0 ≤ A)
    (hCN : ChenNechaev h.natDegree A) {z a : ℤ_[p]} (hz : aeval z h = 0)
    (ha : IsUnit a) (m : ℕ) :
    ∃ J ≤ m, QuasiLocal (h.natDegree : ℝ) A p m J
        (fun j => completeSum (progression h z ((p : ℤ_[p])^j)) a m) ∧
      p ^ m ∣ h.leadingCoeff.natAbs * p ^ (h.natDegree * J) :=
  shifted_progression hk hA hCN hz ha 0 m

/-- Section 7, Case 1. Shifting the local index preserves the same
Chen–Nechaev constant. -/
theorem bad_progression {A : ℝ} (hk : 2 ≤ h.natDegree) (hA : 0 ≤ A)
    (hCN : ChenNechaev h.natDegree A) {z a : ℤ_[p]} (hz : aeval z h = 0)
    (ha : IsUnit a) (m : ℕ) :
    ∃ J ≤ m, QuasiLocal (h.natDegree : ℝ) A p m J
      (fun j => completeSum (progression h z ((p : ℤ_[p])^(j+1))) a m) := by
  obtain ⟨J,hJ,hl,_⟩ := shifted_progression hk hA hCN hz ha 1 m
  exact ⟨J,hJ,hl⟩

omit [Fact p.Prime] in
open Real in
/-- Section 7 uses the sharper π/2 constant, because the total radius
budget over bad primes is 1/2. -/
theorem QuasiLocal.bad_angle {k A : ℝ} {m J : ℕ} {S : ℕ → ℂ}
    (H : QuasiLocal k A p m J S) {σ : ℝ} (hσ : 0 ≤ σ) (hu : σ ≤ 1/(4*k))
    (hsmall : quasiA k A * σ * log p * (p : ℝ)^(σ - 1/k) ≤ 1/2) :
    |(quasiStar p J S σ).arg| ≤
      π / 2 * (quasiA k A * σ * log p * (p : ℝ)^(σ - 1/k)) := by
  have hp := H.p_pos
  have hrel := H.relative hσ hu
  have harg := arg_disk_arcsin hrel (hsmall.trans (by norm_num))
  have hz := (norm_nonneg _).trans hrel
  have h := mul_le_sin (arcsin_nonneg.mpr hz)
    (arcsin_le_pi_div_two _)
  rw [sin_arcsin (by linarith) (by linarith), div_mul_eq_mul_div, div_le_iff₀ pi_pos] at h
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.arg_mul_ofReal _ (by positivity)] at harg
  linarith

end Intersective
