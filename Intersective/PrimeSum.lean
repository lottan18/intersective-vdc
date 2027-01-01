import Intersective.PrimeComplete
import Intersective.PrimePairs
import Intersective.UpperSupport
import Intersective.QuasiMajorFiber

/-! # Section 10.1. The exponential sum over shifted primes

The outer weight is signed. We first take the weighted average of pairs
in the manuscript, then prove the two rearrangements used in Appendix B.
-/

noncomputable section
open Finset Real
namespace Intersective.Shifted

def primes : Set ℤ := {z | ∃ p : ℕ, p.Prime ∧ z = (p : ℤ) - 1}

def Λ' (n : ℕ) : ℝ := if n.Prime then log n else 0

def term (H θ : ℝ) (n : ℕ) : ℂ :=
  ((Λ' n * exp (-(n:ℝ)/H) : ℝ) : ℂ) * quasiPhase (θ * ((n-1 : ℕ) : ℝ))

theorem term_norm {H : ℝ} (hH : 0 < H) (θ : ℝ) (n : ℕ) :
    ‖term H θ n‖ ≤ if n.Prime then log n else 0 := by
  rw [term,norm_mul,norm_quasiPhase,mul_one,Complex.norm_real,Real.norm_eq_abs]
  by_cases hn : n.Prime
  · have hlog := Real.log_nonneg (by exact_mod_cast hn.one_le : 1 ≤ (n:ℝ))
    rw [Λ',ite_eq_left hn, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hlog (exp_le_one_iff.mpr (by
      rw [neg_div]; exact neg_nonpos.mpr (by positivity)))
  · simp [Λ',hn]

def paired (N : ℕ) (H θ : ℝ) (v : ℕ) : ℂ :=
  if hv : v = 0 then 0 else
  letI : NeZero v := ⟨hv⟩
  pairAverage v (fun r => ∑ n ∈ range (N+1) with ((n:ℕ) : ZMod v) = r, term H θ n)

def B (V N : ℕ) (H θ : ℝ) : ℂ := average V (paired N H θ)

def part (N : ℕ) (H θ : ℝ) (d : ℕ) : ℂ :=
  ∑ n ∈ range (N+1), term H θ n * g d (n-1)

theorem paired_eq (N : ℕ) (H θ : ℝ) {v : ℕ} (hv : Squarefree v) :
    paired N H θ v =
      ∑ n ∈ range (N+1), term H θ n * ∏ s ∈ v.primeFactors, (U s (n-1) : ℂ) := by
  let : NeZero v := ⟨hv.ne_zero⟩
  rw [paired, dite_eq_right hv.ne_zero]
  simp_rw [sum_filter]
  rw [pairAverage_sum _ (fun (n:ℕ) r => if (n:ZMod v) = r then term H θ n else 0)]
  refine sum_congr rfl fun n _ => ?_
  rw [pair_pick hv, mul_comm]
  by_cases hn : 1 ≤ n
  · congr 1
    refine prod_congr rfl fun s hs => ?_
    rw [show (n:ZMod v) - 1 = ((n-1:ℕ):ZMod v) by rw [Nat.cast_sub hn,Nat.cast_one],
      ZMod.cast_natCast (Nat.mem_primeFactors.mp hs).2.1]
    rfl
  · have : n = 0 := by omega
    simp [this,term,Λ']

theorem regroup (V N : ℕ) (H θ : ℝ) :
    B V N H θ =
      ∑ n ∈ range (N+1), term H θ n *
        average V (fun v => ∏ s ∈ v.primeFactors, (U s (n-1) : ℂ)) := by
  rw [B, average_congr V (fun v hv => paired_eq N H θ hv)]
  simp only [average,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem decompose (V N : ℕ) (H θ : ℝ) :
    B V N H θ = ∑ d ∈ sq V, part N H θ d := by
  rw [regroup]
  simp_rw [weighted_product, mul_sum]
  rw [sum_comm]
  rfl

theorem part_rat (N : ℕ) (H η : ℝ) (a : ℤ) (q d : ℕ) (hq : 0 < q) :
    part N H (a/(q:ℝ)+η) d =
      ∑ n ∈ range (N+1), term H η n * g d (n-1) * phase a q ((n-1:ℕ) : ZMod q) := by
  let : NeZero q := ⟨hq.ne'⟩
  refine sum_congr rfl fun n _ => ?_
  have he := quasiPhase_rat a ((n-1:ℕ):ℤ) q
  push_cast at he
  rw [term, term, add_mul, quasiPhase_add, he, phase_eq]
  ring

theorem support (V N : ℕ) (H : ℝ) : SupportedReal primes N (B V N H) := by
  let c (n : ℕ) := (Λ' n * exp (-(n:ℝ)/H)) *
    ∑ v ∈ Icc 1 V, weight V v * ∏ s ∈ v.primeFactors, U s (n-1)
  let S := (range (N+1)).filter Nat.Prime
  have hf (n : ℕ) (hn : n ∈ S) : n-1 ∈ freqs primes N := by
    obtain ⟨hr,hp⟩ := mem_filter.mp hn
    have h := mem_range.mp hr
    have h2 := hp.two_le
    exact mem_freqs.mpr ⟨by omega, Or.inl ⟨n,hp,by omega⟩⟩
  refine (supportedReal_sum S (fun n => n-1) c hf).congr fun θ => ?_
  unfold S
  rw [regroup, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · simp only [hp, ↓reduceIte, c,term,average, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_prod]
    ring
  · simp [hp,term,Λ']

end Intersective.Shifted
