import Intersective.WeightedProgressionsShifted
import Intersective.PrimeProgression
import Intersective.PrimeUniform

/-! # Section 10.1. The pairs of progressions in the two sums

We parametrize the line r + r' = 2 by (1+t,1−t). The first coordinate
recovers t, even at 2. Thus summing over the admissible parameters and
summing over the pairs with both coordinates units give the same average.
-/

noncomputable section
open Finset
open scoped Classical
namespace Intersective.Shifted

variable {v : ℕ}

/-- The set ℛᵥ of pairs of reduced residue classes. -/
def R (v : ℕ) [NeZero v] : Finset (ZMod v × ZMod v) :=
  univ.filter fun r => IsUnit r.1 ∧ IsUnit r.2 ∧ r.1 + r.2 = 2

def residuePair (t : ZMod v) : ZMod v × ZMod v := (1+t, 1-t)

/-- The weight wᵥ(r,r') on ℛᵥ. -/
def wPair (r : ZMod v × ZMod v) : ℝ := pairWeight v (r.1-1)

theorem wPair_param (t : ZMod v) : wPair (residuePair t) = pairWeight v t := by
  simp [wPair, residuePair]

theorem wPair_nonneg (r : ZMod v × ZMod v) : 0 ≤ wPair r := pairWeight_nonneg _

variable [NeZero v]

theorem mem_R (r : ZMod v × ZMod v) :
    r ∈ R v ↔ IsUnit r.1 ∧ IsUnit r.2 ∧ r.1 + r.2 = 2 := by simp [R]

theorem pair_param (r : ZMod v × ZMod v) (hr : r ∈ R v) :
    residuePair (r.1-1) = r := by
  have e := ((mem_R r).mp hr).2.2
  apply Prod.ext
  · simp [residuePair]
  · change 1 - (r.1-1) = r.2
    calc
      _ = 2 - r.1 := by ring
      _ = r.2 := by rw [← e, add_sub_cancel_left]

theorem parameter_unique (r : ZMod v × ZMod v) (hr : r ∈ R v) :
    ∃! t : ZMod v, residuePair t = r := by
  refine ⟨r.1-1, pair_param r hr, ?_⟩
  rintro t rfl
  simp [residuePair]

/-- Terms at inadmissible parameters vanish. -/
theorem sum_R (hv : Squarefree v) (f : ZMod v × ZMod v → ℂ) :
    ∑ r ∈ R v, (wPair r : ℂ) * f r =
      ∑ t : ZMod v, (pairWeight v t : ℂ) * f (residuePair t) := by
  let A := univ.filter fun t : ZMod v => residuePair t ∈ R v
  symm
  trans ∑ t ∈ A, (pairWeight v t : ℂ) * f (residuePair t)
  · symm
    refine sum_subset (filter_subset _ _) ?_
    intro t _ ht
    have hz : pairWeight v t = 0 := by
      by_contra h
      obtain ⟨h₁,h₂⟩ := pairWeight_admissible hv t h
      apply ht
      refine mem_filter.mpr ⟨mem_univ _, (mem_R _).mpr ⟨h₁,h₂,?_⟩⟩
      change 1+t+(1-t) = 2
      ring
    simp [hz]
  · refine sum_bij (fun t _ => residuePair t) (fun _ h => (mem_filter.mp h).2) ?_ ?_ ?_
    · intro t _ u _ he
      exact add_left_cancel (show 1 + t = 1 + u from congrArg Prod.fst he)
    · intro r hr
      exact ⟨r.1-1, mem_filter.mpr ⟨mem_univ _, by rwa [pair_param r hr]⟩, pair_param r hr⟩
    · intro t _
      rw [wPair_param]

theorem wPair_sum (hv : Squarefree v) : ∑ r ∈ R v, wPair r = 1 := by
  have h := sum_R hv (fun _ => 1)
  simp only [mul_one, ← Complex.ofReal_sum, pairWeight_sum hv] at h
  exact Complex.ofReal_injective h

/-- An equal share for the two progressions in each pair. -/
def residueAverage (v : ℕ) [NeZero v] (A : ZMod v → ℂ) : ℂ :=
  ∑ r ∈ R v, (wPair r : ℂ) * (v.totient / 2 * A r.1 + v.totient / 2 * A r.2)

theorem residueAverage_eq (hv : Squarefree v) (A : ZMod v → ℂ) :
    residueAverage v A = pairAverage v A :=
  sum_R hv (fun r => v.totient / 2 * A r.1 + v.totient / 2 * A r.2)

theorem average_sq (V : ℕ) (A : ℕ → ℂ) :
    average V A = ∑ v : ↥(sq V), (weight V v.val : ℂ) * A v.val := by
  rw [average, sum_coe_sort (sq V) (fun v => (weight V v : ℂ) * A v)]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro v hv h
  have hs : ¬ Squarefree v := fun e => h (mem_filter.mpr ⟨hv,e⟩)
  simp [weight_zero V hs]

local instance neZeroSq {V : ℕ} (v : ↥(sq V)) : NeZero v.val :=
  ⟨(mem_sq.mp v.property).2.ne_zero⟩

/-- The average over v and over ℛᵥ in (10.1), with H and V as in the paper. -/
theorem witnessSum_eq_pairs (N : ℕ) (θ : ℝ) :
    let H := height N
    let V := ⌊limit H⌋₊
    witnessSum N θ =
      ∑ v : ↥(sq V), (weight V v.val : ℂ) *
        residueAverage v.val (fun r =>
          ∑ n ∈ Icc 1 N with ((n : ℕ) : ZMod v.val) = r, term H θ n) := by
  dsimp only [witnessSum, B]
  rw [average_sq]
  refine sum_congr rfl fun v _ => ?_
  have hv := (mem_sq.mp v.property).2
  rw [residueAverage_eq hv, paired, dite_eq_right hv.ne_zero]
  refine congrArg (_ * ·) (congrArg (pairAverage v.val) ?_)
  funext r
  symm
  refine sum_subset (filter_subset_filter _ ?_) ?_
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  · intro n hn h
    obtain ⟨hn, hr⟩ := mem_filter.mp hn
    have hn' : n = 0 := by
      by_contra hn0
      exact h (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0,
        Nat.le_of_lt_succ (mem_range.mp hn)⟩,hr⟩)
    simp [hn', term, Λ']

/-- The complete sum with the same weights and the same pairs as (10.1). -/
theorem C_eq_pairs (V : ℕ) (a : ℤ) (q : ℕ) [NeZero q] :
    C V a q = ∑ v : ↥(sq V), (weight V v.val : ℂ) *
      (residueAverage v.val (fun r =>
        ∑ x : ZMod q with (r.val + v.val*x.val).Coprime q,
          phase a q (((r.val + v.val*x.val : ℕ) : ZMod q) - 1)) /
        (↑(v.val*q).totient : ℂ)) := by
  rw [C, average_sq]
  refine sum_congr rfl fun v _ => ?_
  have hv := (mem_sq.mp v.property).2
  rw [residueAverage_eq hv, ← pairedT_eq a hv]
  rfl

open scoped ComplexConjugate

/-- For two units, conjugacy of the shifted phases gives precisely the line
used to choose the pairs. This includes the prime 2. -/
theorem mem_R_iff_conjugate (r : ZMod v × ZMod v) (h : IsUnit r.1) (h' : IsUnit r.2)
    {a : ℕ} (ha : a.Coprime v) :
    r ∈ R v ↔ phase a v (r.1-1) = conj (phase a v (r.2-1)) := by
  rw [mem_R, ← phase_neg, phase_eq, phase_eq, ZMod.injective_stdAddChar.eq_iff,
    Int.cast_natCast, ((ZMod.isUnit_iff_coprime a v).mpr ha).mul_right_inj]
  simp only [h, h', true_and]
  rw [← add_eq_zero_iff_eq_neg, show r.1-1+(r.2-1) = r.1+r.2-2 by ring, sub_eq_zero]

theorem wPair_prime {s : ℕ} (hs : s.Prime) (t : ZMod s) :
    wPair (residuePair t) = w s t := by
  simp [wPair_param, pairWeight, hs.primeFactors, ZMod.cast_id]

theorem T_prime {s : ℕ} (hs : s.Prime) (a : ℕ) {d : ℕ} (hd : Squarefree d) :
    T a s d = if s ∣ d then S1 s a else S0 s a := by
  rw [T_prod_progressions (A := fun _ => a) hd hs.prime.squarefree]
  · simp [hs.primeFactors]
  · intro x
    simp [hs.primeFactors, ZMod.cast_id]

/-- Group by s ∣ v before choosing the coefficients. -/
theorem group_at_prime {s : ℕ} (hs : s.Prime) (a V : ℕ) (l : ℕ → ℝ)
    (h₁ : ∑ v ∈ Icc 1 V, l v = 1) (hl : ∀ v, ¬Squarefree v → l v = 0) :
    let bₛ := ∑ v ∈ Icc 1 V with s ∣ v, l v
    ∑ v ∈ Icc 1 V, (l v : ℂ) * T a s v =
      (1-(bₛ:ℂ)) * S0 s a + (bₛ:ℂ) * S1 s a := by
  have he (v : ℕ) : (l v : ℂ) * T a s v =
      (l v : ℂ) * S0 s a +
        ((if s ∣ v then l v else 0 : ℝ) : ℂ) * (S1 s a - S0 s a) := by
    by_cases hv : Squarefree v
    · rw [T_prime hs a hv]
      split_ifs <;> push_cast <;> ring
    · rw [hl v hv]
      split_ifs <;> simp
  dsimp only
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← Complex.ofReal_sum, h₁,
    ← Complex.ofReal_sum, ← sum_filter, Complex.ofReal_one]
  ring

/-- Taking bₛ = 1 removes S₀. The surviving factor S₁ is nonnegative. -/
theorem C_prime {s V : ℕ} (hs : s.Prime) (hsV : s ≤ V) (a : ℕ) :
    C V a s = S1 s a := by
  have hV := hs.pos.trans_le hsV
  change (∑ v ∈ Icc 1 V, (weight V v : ℂ) * T a s v) = _
  have ht := group_at_prime hs a V (weight V) (weight_sum hV) (fun _ h => weight_zero V h)
  dsimp only at ht
  rw [ht, weight_multiples hs.prime.squarefree, ite_eq_left hsV]
  simp

end Intersective.Shifted
