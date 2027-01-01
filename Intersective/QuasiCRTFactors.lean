import Intersective.WeightedProgressionsSingle
import Intersective.QuasiShift
import Intersective.QuasiCRTCharacter
import Intersective.QuasiCRTResidue

/-! # Section 6. Factorization of the progression sums

The numerator chosen at each prime power is independent of both the
residue and the common difference of the progression.
-/
noncomputable section
open Polynomial Finset PadicInt
namespace Intersective

/-- Reduce an arithmetic progression polynomial modulo the exact prime
powers dividing q, with the corresponding local numerators. -/
theorem quasiT_factorization (h : ℤ[X]) {a : ℤ} {q : ℕ} [NeZero q]
    (hcop : a.natAbs.Coprime q) :
    ∃ A : q.primeFactors → ℕ,
      (∀ p, (A p).Coprime (p.val ^ q.factorization p.val)) ∧
      ∀ r v : ℕ, quasiT h r v a q =
        ∏ p : q.primeFactors,
          letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
          quasiT h r v (A p) (p.val ^ q.factorization p.val) := by
  classical
  let M (p : q.primeFactors) := p.val ^ q.factorization p.val
  let φ := ZMod.equivPi q (NeZero.ne q)
  let : ∀ p, NeZero (M p) := fun p =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  obtain ⟨A,hA,hchar⟩ := crtCharacter M φ a hcop
  refine ⟨A,hA,fun r v => ?_⟩
  let F (p : q.primeFactors) (x : ZMod (M p)) :=
    ZMod.stdAddChar ((A p : ZMod (M p)) * aeval ((r : ZMod (M p)) + v*x) h)
  simp only [quasiT, Int.cast_natCast]
  change _ = ∏ p, ∑ x, F p x
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv φ.toEquiv _ _ fun x => ?_
  rw [hchar]
  refine prod_congr rfl fun p _ => ?_
  let π : ZMod q →+* ZMod (M p) := (Pi.evalRingHom _ p).comp φ.toRingHom
  have map_eval (z : ZMod q) : π (aeval z h) = aeval (π z) h :=
    (aeval_algHom_apply π.toIntAlgHom z h).symm
  change ZMod.stdAddChar ((A p : ZMod (M p)) * π (aeval ((r : ZMod q) + v*x) h)) =
    ZMod.stdAddChar ((A p : ZMod (M p)) * aeval ((r : ZMod (M p)) + v*π x) h)
  rw [map_eval, map_add π, map_mul π, map_natCast π, map_natCast π]

/-- The local factors are the p-adic sums of Section 6, with step p^j
where j is the exponent of p in v. -/
theorem quasiT_local (h : ℤ[X]) (hi : Counting.IsIntersective h)
    {p : ℕ} [Fact p.Prime] (a m : ℕ) {v : ℕ} (hv : 0 < v) :
    quasiT h (quasiResidue h hi v) v a (p^m) =
      completeSum (progression h (quasiRoot h hi p) ((p : ℤ_[p])^(v.factorization p))) a m := by
  rw [← localvalue h (quasiResidue h hi v) (quasiRoot h hi p) a hv.ne' m
    (quasiResidue_padic h hi hv p)]
  unfold quasiT completeSum
  refine sum_congr rfl fun x _ => ?_
  rw [progression_eval, map_natCast, map_natCast, map_natCast, Int.cast_natCast]

/-- A reduced local numerator lifts as a unit. -/
theorem padicUnit_of_coprime {p m a : ℕ} [hp : Fact p.Prime]
    (hm : 0 < m) (ha : a.Coprime (p^m)) : IsUnit (a : ℤ_[p]) := by
  have hc := (Nat.coprime_pow_right_iff hm _ _).mp ha
  have hn := hp.out.coprime_iff_not_dvd.mp hc.symm
  by_contra h
  have h' : ¬ IsUnit ((a : ℤ) : ℤ_[p]) := by simpa using h
  have hd := (norm_int_lt_one_iff_dvd (p := p) (a : ℤ)).mp (PadicInt.not_isUnit_iff.mp h')
  exact hn (by exact_mod_cast hd)

/-- Simultaneous local estimates, leading-coefficient divisibilities
and the CRT factorization at all common differences. -/
theorem quasiT_factors {h : ℤ[X]} (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h)
    {C : ℝ} (hC : 0 ≤ C) (hCN : ChenNechaev h.natDegree C)
    {a : ℤ} {q : ℕ} [NeZero q] (hcop : a.natAbs.Coprime q) :
    ∃ (J : ℕ → ℕ) (S : ℕ → ℕ → ℂ),
      (∀ p ∈ q.primeFactors, J p ≤ q.factorization p ∧
        QuasiLocal h.natDegree C p (q.factorization p) (J p) (S p) ∧
        p ^ q.factorization p ∣ h.leadingCoeff.natAbs * p ^ (h.natDegree * J p)) ∧
      ∀ v : ℕ, 0 < v → quasiT h (quasiResidue h hi v) v a q =
        ∏ p ∈ q.primeFactors, S p (v.factorization p) := by
  classical
  obtain ⟨A,hA,hcrt⟩ := quasiT_single_factorization h hi hcop
  let F (p : q.primeFactors) (j : ℕ) :=
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    completeSum (progression h (quasiRoot h hi p.val)
      ((p.val : ℤ_[p.val])^j)) (A p) (q.factorization p.val)
  have hex (p : q.primeFactors) : ∃ J ≤ q.factorization p.val,
      QuasiLocal h.natDegree C p.val (q.factorization p.val) J (F p) ∧
      p.val ^ q.factorization p.val ∣ h.leadingCoeff.natAbs * p.val ^ (h.natDegree * J) := by
    obtain ⟨hp,hd,hq⟩ := Nat.mem_primeFactors.mp p.property
    let : Fact p.val.Prime := ⟨hp⟩
    have hm : 0 < q.factorization p.val :=
      (hp.pow_dvd_iff_le_factorization hq).mp (by simpa)
    exact quasi_progression hk hC hCN (quasiRoot_eval h hi p.val)
      (padicUnit_of_coprime hm (hA p)) _
  choose J hJ hL using hex
  refine ⟨fun p => if hp : p ∈ q.primeFactors then J ⟨p,hp⟩ else 0,
    fun p => if hp : p ∈ q.primeFactors then F ⟨p,hp⟩ else 0, ?_, ?_⟩
  · intro p hp
    simp only [dite_eq_left hp]
    exact ⟨hJ ⟨p,hp⟩,hL ⟨p,hp⟩⟩
  · intro v hv
    rw [hcrt v hv, ← prod_coe_sort q.primeFactors]
    refine prod_congr rfl fun p _ => ?_
    let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    simp only [dite_eq_left p.property]
    exact quasiT_single_local h hi (p := p.val) (A p) (q.factorization p.val) hv

end Intersective
