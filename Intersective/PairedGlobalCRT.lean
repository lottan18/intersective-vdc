import Intersective.PairedDefs
import Intersective.QuasiCRTFactors

/-! # Sections 7 and 8. Combining the local progressions

An index remembers the choice at every prime dividing v. Repeated
progressions are retained with their multiplicities. We take the first
progression in each ordered pair, as in Section 7.1. -/
noncomputable section
open Polynomial Finset PadicInt
namespace Intersective.Paired

/-- Independent choices of local indices. -/
abbrev RowChoice (F : Family) (v : ℕ) :=
  ∀ p : v.primeFactors, (F p.val (v.factorization p.val)).ι

variable {F : Family} {v k : ℕ}

/-- At a prime outside the support the choice is immaterial by Growth.zero. -/
def entry (i : RowChoice F v) (p : ℕ) : (F p (v.factorization p)).ι :=
  if hp : p ∈ v.primeFactors then i ⟨p,hp⟩ else Classical.choice (F p _).ne

def exponent (i : RowChoice F v) (p : ℕ) : ℕ :=
  (F p (v.factorization p)).f (entry i p)

def center (i : RowChoice F v) (p : ℕ) : ℕ :=
  (F p (v.factorization p)).r (entry i p)

/-- The common difference for this choice of progressions. -/
def step (i : RowChoice F v) : ℕ := ∏ p ∈ v.primeFactors, p ^ exponent i p

theorem step_pos (i : RowChoice F v) : 0 < step i :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem step_factorization (g : Growth k F) (i : RowChoice F v) (p : ℕ) [hp : Fact p.Prime] :
    (step i).factorization p = exponent i p := by
  unfold step
  rw [Nat.factorization_prod_apply (fun s hs => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hs).ne_zero)]
  by_cases hpv : p ∈ v.primeFactors
  · rw [sum_eq_single_of_mem p hpv]
    · simp [Nat.factorization_pow, hp.out.factorization]
    · intro r hr hne
      simp [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hr).factorization, hne]
  · have he : v.factorization p = 0 := by
      exact Finsupp.notMem_support_iff.mp hpv
    have he' : exponent i p = 0 := by
      unfold exponent
      generalize entry i p = t
      revert t
      rw [he]
      exact fun t => (g.zero p hp.out t).2
    rw [he']
    refine sum_eq_zero fun r hr => ?_
    have hne : r ≠ p := by rintro rfl; exact hpv hr
    simp [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hr).factorization, hne]

/-- The CRT representative in [0,ℓ). -/
def rowResidue (i : RowChoice F v) : ℕ :=
  ((ZMod.equivPi (step i) (step_pos i).ne').symm
    (fun p => (center i p.val : ZMod (p.val ^ (step i).factorization p.val)))).val

theorem residue_lt (i : RowChoice F v) : rowResidue i < step i := by
  let : NeZero (step i) := ⟨(step_pos i).ne'⟩
  exact ZMod.val_lt _

theorem residue_mod (i : RowChoice F v) (p : ℕ) [hp : Fact p.Prime] :
    (rowResidue i : ZMod (p ^ (step i).factorization p)) = center i p := by
  by_cases h : p ∣ step i
  · let : NeZero (step i) := ⟨(step_pos i).ne'⟩
    let s : (step i).primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp.out,h,(step_pos i).ne'⟩⟩
    let φ := ZMod.equivPi (step i) (step_pos i).ne'
    have he : φ (rowResidue i : ZMod (step i)) =
        fun t : (step i).primeFactors => (center i t.val : ZMod (t.val ^ (step i).factorization t.val)) := by
      rw [rowResidue, ZMod.natCast_zmod_val]
      exact φ.apply_symm_apply _
    rw [map_natCast] at he
    exact congrFun he s
  · rw [Nat.factorization_eq_zero_of_not_dvd h]
    let : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _

theorem step_bound (g : Growth k F) :
    ∃ C : ℕ, 0 < C ∧ ∀ {v : ℕ}, 0 < v → ∀ i : RowChoice F v, step i ≤ C * v^k := by
  obtain ⟨X₀,M,hM⟩ := g.upper
  let c (p : ℕ) := if 0 < p ∧ p ≤ X₀ then p ^ M else 1
  have hc (p : ℕ) : 0 < c p := by
    unfold c
    split
    · exact pow_pos (by tauto) _
    · exact one_pos
  let D := Icc 1 X₀
  refine ⟨∏ p ∈ D, c p, prod_pos fun p _ => hc p, ?_⟩
  intro v hv i
  have hc' : ∏ p ∈ v.primeFactors, c p ≤ ∏ p ∈ D, c p := by
    calc
      _ = ∏ p ∈ v.primeFactors ∩ D, c p := by
        refine (prod_subset inter_subset_left fun p _ hp => ?_).symm
        unfold c
        rw [ite_eq_right]
        exact fun h => hp (mem_inter.mpr ⟨by assumption,mem_Icc.mpr h⟩)
      _ ≤ _ := prod_le_prod_of_subset_of_one_le inter_subset_right fun p _ _ => hc p
  refine le_trans ?_ (Nat.mul_le_mul_right _ hc')
  have hv' : (∏ p ∈ v.primeFactors, (p^v.factorization p)^k) = v^k := by
    rw [prod_pow, show (∏ p ∈ v.primeFactors, p ^ v.factorization p) = v from
      Nat.prod_factorization_pow_eq_self hv.ne']
  rw [← hv', ← prod_mul_distrib]
  apply prod_le_prod
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hf : exponent i p ≤ k * v.factorization p + if p ≤ X₀ then M else 0 :=
    hM p hpp _ _
  refine le_trans (Nat.pow_le_pow_right hpp.pos hf) ?_
  rw [pow_add, mul_comm k, pow_mul, mul_comm]
  simp [c, hpp.pos, apply_ite (p ^ ·)]


/-- The other prime powers in the common difference only contribute
a unit and the choice of CRT representative only a translation. -/
theorem local_T (g : Growth k F) (h : ℤ[X]) (i : RowChoice F v) (p : ℕ)
    [Fact p.Prime] (a m : ℕ) :
    quasiT h (rowResidue i) (step i) a (p^m) =
      quasiT h (center i p) (p^exponent i p) a (p^m) := by
  have hm : (p : ℤ_[p]) ^ (step i).factorization p ∣
      (center i p : ℤ_[p]) - (rowResidue i : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast, map_natCast, sub_eq_zero, residue_mod i p]
  have hu := localvalue h (rowResidue i) (center i p) a (step_pos i).ne' m hm
  rw [step_factorization g] at hu
  have hT (r u : ℕ) :
      quasiT h r u a (p^m) = completeSum (progression h (r : ℤ_[p]) u) a m := by
    unfold quasiT completeSum
    refine sum_congr rfl fun x _ => ?_
    rw [progression_eval, map_natCast, map_natCast, map_natCast, Int.cast_natCast]
  rw [hT,hT,Nat.cast_pow,hu]

def avg {ι : Type} [Fintype ι] (f : ι → ℂ) : ℂ :=
  (∑ i, f i) / Fintype.card ι

theorem avg_const {ι : Type} [Fintype ι] [Nonempty ι] (z : ℂ) :
    avg (fun _ : ι => z) = z := by
  have h : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, mul_div_cancel_left₀ _ h]

/-- Averaging independently over all the primes dividing v. The product
to be averaged may involve primes outside v, where the column is constant. -/
theorem avg_prod (D : Finset ℕ)
    (f : (p : ℕ) → (F p (v.factorization p)).ι → ℂ)
    (h1 : ∀ p ∉ D, ∀ t, f p t = 1)
    (h2 : ∀ p ∉ v.primeFactors, ∀ t u, f p t = f p u) :
    avg (fun i : RowChoice F v => ∏ p ∈ D, f p (entry i p)) =
      ∏ p ∈ D, avg (f p) := by
  classical
  let E := D ∪ v.primeFactors
  let A := ∏ p ∈ E \ v.primeFactors, avg (f p)
  have hE : v.primeFactors ⊆ E := subset_union_right
  have hi (i : RowChoice F v) :
      ∏ p ∈ D, f p (entry i p) = A * ∏ p : v.primeFactors, f p.val (i p) := by
    rw [prod_subset (show D ⊆ E from subset_union_left) (fun p _ hp => h1 p hp _),
      ← prod_sdiff hE, ← prod_coe_sort v.primeFactors]
    congr 1
    · refine prod_congr rfl fun p hp => ?_
      have he : f p = fun _ => f p (entry i p) := funext fun t => h2 p (mem_sdiff.mp hp).2 _ _
      exact (congrArg avg he |>.trans (avg_const _)).symm
    · refine prod_congr rfl fun p _ => ?_
      simp [entry,p.property]
  have hu (p : ℕ) (_ : p ∈ E) (hp : p ∉ D) : avg (f p) = 1 :=
    (congrArg avg (funext (h1 p hp))).trans (avg_const _)
  rw [prod_subset (show D ⊆ E from subset_union_left) hu, ← prod_sdiff hE,
    ← prod_coe_sort v.primeFactors]
  simp only [hi,avg, ← Finset.mul_sum, mul_div_assoc]
  congr 1
  rw [prod_div_distrib,Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod]


/-- Complete sum averaged over the choices at v. -/
def T (h : ℤ[X]) (F : Family) (v : ℕ) (a : ℤ) (q : ℕ) : ℂ :=
  if hq : q ≠ 0 then
    letI : NeZero q := ⟨hq⟩
    avg (fun i : RowChoice F v => quasiT h (rowResidue i) (step i) a q)
  else 0

theorem T_eq (h : ℤ[X]) (F : Family) (v : ℕ) (a : ℤ) (q : ℕ) [NeZero q] :
    T h F v a q = avg (fun i : RowChoice F v => quasiT h (rowResidue i) (step i) a q) := by
  rw [T,dite_eq_left (NeZero.ne q)]

/-- Lemma 5.4 for the family of pairs. The numerator A at each prime
depends only on a and q, so the same numerators work for every v. -/
theorem T_factors (h : ℤ[X]) (g : Growth k F) : Factors h F (T h F) := by
  intro a q _ hcop
  obtain ⟨A,hA,hcrt⟩ := quasiT_factorization h hcop
  refine ⟨A,hA,fun v _ => ?_⟩
  let f (p : ℕ) (t : (F p (v.factorization p)).ι) : ℂ :=
    if hp : p ∈ q.primeFactors then
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      quasiT h ((F p (v.factorization p)).r t) (p^(F p (v.factorization p)).f t)
        (A ⟨p,hp⟩) (p^q.factorization p)
    else 1
  have h1 (p : ℕ) (hp : p ∉ q.primeFactors) (t) : f p t = 1 := by
    simp only [f,dite_eq_right hp]
  have h2 (p : ℕ) (hp : p ∉ v.primeFactors) (t u) : f p t = f p u := by
    by_cases hq : p ∈ q.primeFactors
    · have hpp := Nat.prime_of_mem_primeFactors hq
      have he : v.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      have hz (t : (F p (v.factorization p)).ι) :
          (F p (v.factorization p)).r t = 0 ∧ (F p (v.factorization p)).f t = 0 := by
        revert t
        rw [he]
        exact g.zero p hpp
      simp only [f,dite_eq_left hq,(hz t).1,(hz t).2,(hz u).1,(hz u).2]
    · rw [h1 p hq,h1 p hq]
  rw [T_eq]
  refine Eq.trans ?_ ((avg_prod q.primeFactors f h1 h2).trans ?_)
  · apply congrArg avg
    funext i
    rw [hcrt, ← prod_coe_sort q.primeFactors]
    refine prod_congr rfl fun p _ => ?_
    let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    simp only [f, dite_eq_left p.property]
    exact
      local_T g h i p.val (A p) (q.factorization p.val)
  · rw [← prod_coe_sort q.primeFactors]
    refine prod_congr rfl fun p _ => ?_
    simp only [f,dite_eq_left p.property,avg,S]

end Intersective.Paired
