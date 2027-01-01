import Intersective.SharpLoss
import Intersective.SharpComparison
import Intersective.SeriesConverse

/-!
# From the finite comparison to the sharp lower bound

Choose the primes in the dyadic interval with upper endpoint
`(log N)^(2/3)` and take the first depth for which the modulus exceeds
`N`. This puts the finite comparison in the range of `total_loss`.
-/
noncomputable section
open Polynomial Finset Filter Real
namespace Intersective.Sharp

theorem lower_all {h : ℤ[X]} (hs : ¬ Symmetry h) (hprimes : BadPrimeInput h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      exp (-C * scale N) ≤ delta (allValues h) N := by
  obtain ⟨c,C,hc,hC,hprime⟩ := select_primes (hprimes.density hs)
  let R := digitExponent h.natDegree
  obtain ⟨B,hB,hL⟩ := total_loss R c C hc hC
  obtain ⟨p₀,hp₀⟩ := eventually_atTop.mp hprimes.digits
  have hlog : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨B,hB,?_⟩
  filter_upwards [scale_tendsto.eventually hprime,hL,eventually_gt_atTop 0,
    scale_tendsto.eventually_ge_atTop (2 * (p₀:ℝ)),hlog.eventually_ge_atTop 1]
      with N hsel hnum hN hlarge hlogN
  let y := scale N
  let P := band (IsBad h) y
  let Q := ∏ p ∈ P, p
  let m := Nat.log Q N + 1
  obtain ⟨hK,hKy,hQ,_,hcq,hCq⟩ := hsel
  have hQ' : 1 < Q := hQ
  have hd (p : ℕ) (hm : p ∈ P) : DigitProperties h R p := by
    obtain ⟨_,hlt,_,hb⟩ := mem_band.mp hm
    apply hp₀ p _ hb
    exact_mod_cast (show (p₀:ℝ) ≤ p by unfold y at hlt; linarith)
  have hlo : Q^(m-1) ≤ N := Nat.pow_log_le_self Q hN.ne'
  have hhi : N < Q^m := Nat.lt_pow_succ_log_self hQ' N
  have hlog2 : 1 ≤ log (2*(N:ℝ)) :=
    hlogN.trans (log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  apply le_delta
  intro a₀ a hw
  exact (hnum Q m P.card hQ' hcq hCq hlo hK hKy).trans
    (comparison (digitExponent_pos h.natDegree) (P := P) (Q := Q) (m := m) (y := y) rfl
      (fun _ hm => (mem_band.mp hm).1) (fun _ hm => (mem_band.mp hm).2.2.1)
      hd hK hN hlog2 hhi hw)

end Intersective.Sharp
