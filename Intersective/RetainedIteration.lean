import Intersective.RetainedDigits
import Intersective.RetainedLoss

/-! # Iterating the comparison

The bound P₁(0) ≥ 1/Q comes from the grouped coefficients. For every
j ≥ 1, all retained frequencies are divisible by every p in the band,
so the same digit function works at all subsequent steps.
-/
noncomputable section
open Polynomial Finset Filter Real
namespace Intersective.Retained

section Steps
variable {h : ℤ[X]} {P : Finset ℕ} [∀ i : ↥P, Fact i.val.Prime]
    {Q R N : ℕ} [NeZero Q] {y : ℝ} {a : ℕ → ℝ} {a₀ : ℝ}
    (hw : Witness (allValues h) N a₀ a)
    (hQ : Q = ∏ p ∈ P, p) (hy : 2 ≤ y) (hlog : 1 ≤ log y)
    (hK : 1 ≤ P.card) (hKy : (P.card:ℝ) ≤ y) (hPy : ∀ p ∈ P, (p:ℝ) ≤ y)
    (hs : 1 ≤ log (2 * (Q:ℝ))) (hR : 0 < R) (hd : ∀ p ∈ P, DigitProperties h R p)

include hw hQ in
/-- The weaker comparison, including j = 0. -/
theorem crude (j : ℕ) :
    1 / (Q:ℝ)^j ≤ retained (freqs (allValues h) N) Q j a a₀ 0 := by
  induction j with
  | zero => rw [pow_zero,div_one,start]; exact hw.2.ge
  | succ j ih =>
    rw [pow_succ,← div_div]
    exact (div_le_div_of_nonneg_right ih (Nat.cast_nonneg _)).trans
      (first_bound hQ (nonnegative hQ hw.1 j))

include hw hQ hy hlog hK hKy hPy hs hR hd in
/-- One step with Cₖ = stepConstant R. -/
theorem step {j : ℕ} (hj : 1 ≤ j) :
    η y R * retained (freqs (allValues h) N) Q j a a₀ 0 ≤
      retained (freqs (allValues h) N) Q (j+1) a a₀ 0 := by
  have hQ0 := NeZero.pos Q
  have hpos := lt_of_lt_of_le (by positivity : 0 < 1 / (Q:ℝ)^j) (crude hw hQ j)
  have hP := nonnegative hQ hw.1 j
  have hsec := sector hQ hPy hR hd hj hP hpos
  exact (mul_le_mul_of_nonneg_right (η_le_loss R hQ hy hlog hK hKy hPy hs) hpos.le).trans
    (comparison hQ hP (by linarith) hK hs hsec)

include hw hQ hy hlog hK hKy hPy hs hR hd in
/-- After m steps the lower bound is η^(m-1)/Q. -/
theorem iterate {m : ℕ} (hm : 1 ≤ m) :
    (η y R)^(m-1) / Q ≤ retained (freqs (allValues h) N) Q m a a₀ 0 := by
  induction m, hm using Nat.le_induction with
  | base => simpa using crude hw hQ 1
  | succ j hj ih =>
    rw [show j+1-1 = (j-1)+1 by omega,pow_succ',mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left ih (η_pos y R).le).trans
      (step hw hQ hy hlog hK hKy hPy hs hR hd hj)

end Steps

theorem last {F : Set ℤ} {N Q m : ℕ} (hm : N < Q^m) (a : ℕ → ℝ) (a₀ x : ℝ) :
    retained (freqs F N) Q m a a₀ x = a₀ := by
  have he : support (freqs F N) Q m = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨hn,hd⟩ := mem_support.mp hn
    obtain ⟨hpos,hle⟩ := (mem_freqs.mp hn).1
    exact hm.not_ge ((Nat.le_of_dvd hpos hd).trans hle)
  rw [expand,he,sum_empty,add_zero]

theorem lower_all {h : ℤ[X]} (hs : ¬ Symmetry h) (input : BadPrimeInput h) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      exp (-B * lowerScale N) ≤ delta (allValues h) N := by
  obtain ⟨c,C,hc,hC,hprime⟩ := select_primes (input.density hs)
  let R := digitExponent h.natDegree
  obtain ⟨B,hB,hL⟩ := total_loss R c C hc hC
  obtain ⟨p₀,hp₀⟩ := eventually_atTop.mp input.digits
  refine ⟨B,hB,?_⟩
  filter_upwards [lowerScale_tendsto.eventually hprime,hL,eventually_gt_atTop 0,
    lowerScale_tendsto.eventually_ge_atTop (2 * (p₀:ℝ)),
    lowerScale_tendsto.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp lowerScale_tendsto).eventually_ge_atTop 1]
      with N hsel hnum hN hlarge hy hlog
  let y := lowerScale N
  let P := band (IsBad h) y
  let Q := ∏ p ∈ P, p
  let m := Nat.log Q N + 1
  obtain ⟨hK,hKy,hQ,hsQ,hcq,hCq⟩ := hsel
  have hQ' : 1 < Q := hQ
  have hQ0 : 0 < Q := by omega
  let _ : NeZero Q := ⟨hQ0.ne'⟩
  let _ : ∀ i : ↥P, Fact i.val.Prime := fun i => ⟨(mem_band.mp i.property).1⟩
  have hd (p : ℕ) (hm : p ∈ P) : DigitProperties h R p := by
    obtain ⟨_,hlt,_,hb⟩ := mem_band.mp hm
    apply hp₀ p _ hb
    exact_mod_cast (show (p₀:ℝ) ≤ p by unfold y at hlt; linarith)
  have hlo : Q^(m-1) ≤ N := Nat.pow_log_le_self Q hN.ne'
  have hhi : N < Q^m := Nat.lt_pow_succ_log_self hQ' N
  apply le_delta
  intro a₀ a hw
  have hi := iterate hw (Q := Q) (P := P) rfl hy hlog hK hKy
    (fun _ hm => (mem_band.mp hm).2.2.1) hsQ (digitExponent_pos _) hd
    (show 1 ≤ m from Nat.succ_pos _)
  rw [last hhi] at hi
  exact (hnum Q m hQ' hcq hCq hlo).trans hi

end Intersective.Retained
