import Intersective.BourgainEstimate
import Intersective.BourgainScaleDefs
import Intersective.BourgainLinear

/-! # The Vinogradov moment at the critical exponent

For polynomials of degree d+1 use s = d(d+1)/2. The d(d−1)/2 powers
of N from the low power-sum classes and the s powers from the mean
value theorem combine to give exactly d² powers of N.
-/

noncomputable section
open Polynomial Finset

namespace Intersective.Bourgain

private theorem critical_mul (d : ℕ) : 2 * (d*(d+1)/2) = d*(d+1) := by
  have he := sum_range_id_mul_two (d+1)
  rw [sum_range_id, Nat.add_sub_cancel, mul_comm (d+1) d, mul_comm _ 2] at he
  exact he

private theorem critical_add (d : ℕ) : d*(d-1)/2 + d*(d+1)/2 = d^2 := by
  have he := sum_range_id (d+1)
  rw [sum_range_succ, sum_range_id, Nat.add_sub_cancel, mul_comm (d+1) d] at he
  have hm := critical_mul d
  nlinarith

private theorem cost {s d t N : ℕ} {ε A : ℝ} (hN : 1 ≤ N)
    (h : t + s = d^2)
    (hc : (criticalCount s d (2*N):ℝ) ≤ A * (↑(2*N):ℝ)^((s:ℝ)+ε)) :
    (↑((s+1)^d * (2*N)^t) : ℝ) * (criticalCount s d (2*N):ℝ) ≤
      (((s:ℝ)+1)^d * (2:ℝ)^t * A * (2:ℝ)^((s:ℝ)+ε)) *
        (N:ℝ)^((d:ℝ)^2+ε) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have he : (t:ℝ) + ((s:ℝ)+ε) = (d:ℝ)^2+ε := by
    rw [← add_assoc, ← Nat.cast_add, h, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg ((s+1)^d * (2*N)^t))).trans_eq ?_
  push_cast
  rw [mul_pow, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hn.le, ← he,
    Real.rpow_add hn (t:ℝ), Real.rpow_natCast]
  ring

theorem raw_of_vmvt {d : ℕ} (hd : 1 ≤ d) (hvmvt : CriticalVMVT d) : BourgainRaw d := by
  intro ε he
  obtain ⟨A,hA,hC⟩ := hvmvt ε he
  let s := d*(d+1)/2
  let t := d*(d-1)/2
  have hs : 2*s = d*(d+1) := critical_mul d
  have hs' : 0 < s := by nlinarith
  let D := ((d:ℝ)+1) * (s:ℝ) * (2:ℝ)^d
  have hD : 0 < D := by unfold D; positivity
  refine ⟨((s:ℝ)+1)^d * (2:ℝ)^t * A * (2:ℝ)^((s:ℝ)+ε),D,by positivity,hD,?_⟩
  intro P hP p q hq hcop hap N hN
  have hbound := shifted_moment s hN hP
  rw [hs] at hbound
  refine hbound.trans ?_
  have hcost := cost hN (critical_add d) (hC (2*N) (by omega))
  have hlin := bourgain_linear (M := (d+1)*s*(2*N)^d) (N := N) hq hcop hap
  have hden : (↑((d+1)*s*(2*N)^d) : ℝ) = D * (N:ℝ)^d := by
    unfold D
    push_cast
    ring
  rw [hden] at hlin
  exact mul_le_mul hcost hlin
    (sum_nonneg fun _ _ => Real.linearExpBound_nonneg _ _) (by positivity)

end Intersective.Bourgain
