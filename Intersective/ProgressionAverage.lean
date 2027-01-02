import Intersective.PairedGlobalCRT
import Intersective.QuasiUpperSupport

/-! # Section 4. Arbitrary collections of progressions

A finite index type permits repeated progressions. The progression
step, the residue, and the inner collection may vary with v. Neither
multiplicativity nor a particular formula for the outer weights is
assumed in the circle criterion.
-/
noncomputable section
open Finset Real Polynomial
open Intersective.Paired (avg avg_const)
namespace Intersective.SectionFour

structure Row where
  ι : Type
  finite : Fintype ι
  nonempty : Nonempty ι
  r : ι → ℕ
  ℓ : ι → ℕ
  lt : ∀ i, r i < ℓ i

attribute [instance] Row.finite Row.nonempty

abbrev Family := ℕ → Row

def Bounded (k M : ℕ) (V : ℝ) (F : Family) : Prop :=
  ∀ v ∈ Icc 1 ⌊V⌋₊, ∀ i : (F v).ι, (F v).ℓ i ≤ M * v^k

structure Weights (V : ℝ) (w : ℕ → ℝ) : Prop where
  one : ∑ v ∈ Icc 1 ⌊V⌋₊, w v = 1
  bound : ∀ v ∈ Icc 1 ⌊V⌋₊, |w v| ≤ V / (v:ℝ)

def T (h : ℤ[X]) (F : Family) (v : ℕ) (a : ℤ) (q : ℕ) : ℂ :=
  if hq : q ≠ 0 then
    letI : NeZero q := ⟨hq⟩
    avg (fun i : (F v).ι => quasiT h ((F v).r i) ((F v).ℓ i) a q)
  else 0

theorem T_eq (h : ℤ[X]) (F : Family) (v : ℕ) (a : ℤ) (q : ℕ) [NeZero q] :
    T h F v a q = avg (fun i : (F v).ι => quasiT h ((F v).r i) ((F v).ℓ i) a q) := by
  rw [T,dite_eq_left (NeZero.ne q)]

/-- Equation (4.2) with the common cutoff X. -/
def BH (h : ℤ[X]) (F : Family) (n₀ : ℕ) (V : ℝ) (w : ℕ → ℝ) (X H θ : ℝ) : ℂ :=
  ∑ v ∈ Icc 1 ⌊V⌋₊, (w v : ℂ) *
    avg (fun i : (F v).ι => quasiSum h ((F v).r i) ((F v).ℓ i) n₀ ⌊X⌋₊ H θ)

/-- Equation (4.4), before dividing by the denominator q. -/
def globalC (h : ℤ[X]) (F : Family) (V : ℕ) (w : ℕ → ℝ) (a : ℤ) (q : ℕ) : ℂ :=
  ∑ v ∈ Icc 1 V, (w v : ℂ) * T h F v a q

theorem T_zero (h : ℤ[X]) (F : Family) (v : ℕ) : T h F v 0 1 = 1 := by
  rw [T_eq]
  simp only [quasiT,Int.cast_zero,zero_mul,AddChar.map_zero_eq_one]
  simpa using (avg_const (ι := (F v).ι) (1:ℂ))

theorem norm_avg_le {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → ℂ} {B : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ B) : ‖avg f‖ ≤ B := by
  rw [avg,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hf i).trans_eq (by simp [mul_comm]))

theorem avg_sub_div_mul {ι : Type} [Fintype ι] (f g : ι → ℂ) (q J : ℂ) :
    avg f - avg g / q * J = avg (fun i => f i - g i / q * J) := by
  rw [avg,avg,avg,sum_sub_distrib,← sum_mul,← sum_div]
  ring

private theorem supported_average {ι : Type} [Fintype ι] {N : ℕ} {D : Set ℤ}
    (P : ι → ℝ → ℂ) (hP : ∀ i, SupportedReal D N (P i)) :
    SupportedReal D N (fun θ => avg (fun i => P i θ)) := by
  apply (SupportedReal.combine (s := univ) P (fun _ => (Fintype.card ι:ℝ)⁻¹)
    (fun i _ => hP i)).congr
  intro θ
  rw [← mul_sum,avg,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_inv_mul]

theorem BH_support (h : ℤ[X]) (F : Family) {n₀ N : ℕ}
    (h0 : 1 ≤ n₀) (hs : ∀ n : ℕ, n ∈ Icc n₀ ⌊quasiX h N⌋₊ →
      0 < h.eval (n:ℤ) ∧ h.eval (n:ℤ) ≤ N) (V : ℝ) (w : ℕ → ℝ) (H : ℝ) :
    SupportedReal (values h) N (BH h F n₀ V w (quasiX h N) H) := by
  unfold BH
  apply SupportedReal.combine
  intro v _
  apply supported_average
  intro i
  let s := (Icc n₀ ⌊quasiX h N⌋₊).filter (fun n => n % (F v).ℓ i = (F v).r i)
  let f (n : ℕ) := (h.eval (n:ℤ)).toNat
  let c (n : ℕ) := ((F v).ℓ i:ℝ) * quasiSmooth h.natDegree H n
  have hcast (n : ℕ) (hn : n ∈ s) : (f n:ℤ) = h.eval (n:ℤ) :=
    Int.toNat_of_nonneg (hs n (mem_filter.mp hn).1).1.le
  have hf (n : ℕ) (hn : n ∈ s) : f n ∈ freqs (values h) N := by
    have hr := (mem_filter.mp hn).1
    obtain ⟨hp,hu⟩ := hs n hr
    rw [← hcast n hn] at hp hu
    exact mem_freqs.mpr ⟨⟨by exact_mod_cast hp, by exact_mod_cast hu⟩,
      Or.inl ⟨hp.ne',n,h0.trans (mem_Icc.mp hr).1,(hcast n hn).symm⟩⟩
  apply (supportedReal_sum s f c hf).congr
  intro θ
  rw [quasiSum,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [← hcast n hn,Int.cast_natCast, show c n = _ from rfl,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

/-- Reduce an integer numerator to the representative used in the finite
set of major arcs. This also treats q = 1. -/
theorem globalC_reduce (h : ℤ[X]) (F : Family) (V : ℕ) (w : ℕ → ℝ)
    (a : ℤ) (q : ℕ) [NeZero q] (hcop : a.natAbs.Coprime q) :
    ∃ b : ℕ, b < q ∧ b.Coprime q ∧ globalC h F V w b q = globalC h F V w a q := by
  refine ⟨(a : ZMod q).val,ZMod.val_lt _,?_,?_⟩
  · rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    have hv := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with he | he
    · have he' := congrArg (fun t : ℤ => (t : ZMod q)) he
      simp only [Int.cast_natCast] at he'
      rw [he']
      exact hv
    · have he' := congrArg (fun t : ℤ => (t : ZMod q)) he
      simp only [Int.cast_neg, Int.cast_natCast] at he'
      rw [he']
      exact hv.neg
  · simp only [globalC,T_eq,quasiT,Int.cast_natCast,ZMod.natCast_zmod_val]

end Intersective.SectionFour
