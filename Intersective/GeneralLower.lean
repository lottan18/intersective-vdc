import Intersective.Iteration
import Intersective.GeneralLoss
import Intersective.PrimeSelection
import Intersective.Symmetry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Lower bound conditional on the digit and density properties of
bad primes proved in Appendix F. -/
open Finset Polynomial Real Filter
noncomputable section
namespace Intersective

def digitExponent (k : ℕ) := (Icc 1 k).lcm id

theorem digitExponent_pos (k : ℕ) : 0 < digitExponent k :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun _ hm => Nat.ne_of_gt (mem_Icc.mp hm).1))

/-- Disjoint digits (Lemma 10.1), stability under powers as in the proof
of Lemma 10.2, and the prime count in Lemma 10.3. -/
structure BadPrimeInput (h : ℤ[X]) : Prop where
  digits : ∀ᶠ p : ℕ in atTop, IsBad h p → DigitProperties h (digitExponent h.natDegree) p
  density : ¬ Symmetry h → DensePrimes (IsBad h)

def lowerScale (N : ℕ) := (log N * log (log N)) ^ ((2:ℝ)/3)

theorem lowerScale_tendsto : Tendsto lowerScale atTop atTop := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp
    (hl.atTop_mul_atTop₀ (tendsto_log_atTop.comp hl))

theorem general_lower_all {h : ℤ[X]} (hs : ¬ Symmetry h) (input : BadPrimeInput h) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, exp (-B * lowerScale N) ≤ delta (allValues h) N := by
  obtain ⟨c,C,hc,hC,hprime⟩ := select_primes (input.density hs)
  let R := digitExponent h.natDegree
  obtain ⟨B,hB,hL⟩ := general_loss R c C hc hC
  obtain ⟨p₀,hp₀⟩ := eventually_atTop.mp input.digits
  refine ⟨B,hB,?_⟩
  filter_upwards [lowerScale_tendsto.eventually hprime, hL, eventually_gt_atTop 0,
    lowerScale_tendsto.eventually_ge_atTop (2 * (p₀ : ℝ))] with N hsel hnum hN hy
  let y := lowerScale N
  let P := band (IsBad h) y
  let Q := ∏ p ∈ P, p
  obtain ⟨hK,hKy,hQ,hsQ,hcq,hCq⟩ := hsel
  have hQ' : 1 < Q := hQ
  have hQ0 : 0 < Q := by omega
  let _ : NeZero Q := ⟨hQ0.ne'⟩
  have hh (p : ℕ) (hm : p ∈ P) : DigitProperties h R p := by
    obtain ⟨_,hlt,_,hb⟩ := mem_band.mp hm
    apply hp₀ p _ hb
    exact_mod_cast (show (p₀ : ℝ) ≤ p by unfold y at hlt; linarith)
  let m := Nat.log Q N
  have hm : (m : ℝ) * log Q ≤ log N := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self Q hN.ne')
  apply le_delta
  intro a₀ a hw
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  exact (hnum Q P.card m hQ' hK hKy hcq hCq hm).trans
    (iterate_grid hw P (fun _ hm => (mem_band.mp hm).1) Q rfl hK hy0
      (fun _ hm => (mem_band.mp hm).2.2.1) hsQ (digitExponent_pos _) hh m
      (Nat.lt_pow_succ_log_self hQ' N))

theorem general_lower {h : ℤ[X]} (hs : ¬ Symmetry h) (input : BadPrimeInput h) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, exp (-B * lowerScale N) ≤ delta (values h) N := by
  obtain ⟨B,hB,h⟩ := general_lower_all hs input
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with N hN
  exact hN.trans (delta_mono (by
    rintro z ⟨hz,n,_,he⟩
    exact ⟨hz,n,he⟩) N)

end Intersective
