import Intersective.WeightedProgressionsRows

/-!
# Section 4. Grouping by the valuation and taking finite differences

The exact weights on the classes νₚ(v) = j are consecutive differences
of the b's, with b set equal to zero beyond V. Summing by parts gives
(4.8). Dropping the cutoff gives (4.9) for a stabilizing sequence.
-/
noncomputable section
open Finset Polynomial
namespace Intersective.SectionFour
variable {p V : ℕ} {w b : ℕ → ℝ} {T₀ S : ℕ → ℂ}

def cutWeight (p V : ℕ) (b : ℕ → ℝ) (j : ℕ) :=
  if p^j ≤ V then b (p^j) else 0

theorem multiples (hp : p.Prime)
    (hw : ∀ d ∈ Icc 1 V, (∑ v ∈ Icc 1 V with d ∣ v, w v) = b d) (j : ℕ) :
    (∑ v ∈ Icc 1 V with p^j ∣ v, w v) = cutWeight p V b j := by
  rw [cutWeight]
  split
  next h => exact hw _ (mem_Icc.mpr ⟨pow_pos hp.pos _,h⟩)
  next h =>
    apply sum_eq_zero
    intro v hv
    obtain ⟨hv,hd⟩ := mem_filter.mp hv
    obtain ⟨hl,hu⟩ := mem_Icc.mp hv
    exact (h ((Nat.le_of_dvd hl hd).trans hu)).elim

theorem valuation_slice (hp : p.Prime)
    (hw : ∀ d ∈ Icc 1 V, (∑ v ∈ Icc 1 V with d ∣ v, w v) = b d) (j : ℕ) :
    (∑ v ∈ Icc 1 V with v.factorization p = j, w v) =
      cutWeight p V b j - cutWeight p V b (j+1) := by
  rw [← multiples hp hw,← multiples hp hw,sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun v hv => ?_
  have hv0 : v ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hv).1
  simp only [hp.pow_dvd_iff_le_factorization hv0]
  split_ifs <;> simp <;> omega

/-- Collecting the terms with the same valuation. This statement needs
the dependence on νₚ(v) only on the support of the weights. -/
theorem grouped (hp : p.Prime)
    (hw : ∀ d ∈ Icc 1 V, (∑ v ∈ Icc 1 V with d ∣ v, w v) = b d)
    (hT : ∀ v ∈ Icc 1 V, w v ≠ 0 → T₀ v = S (v.factorization p)) :
    (∑ v ∈ Icc 1 V, (w v:ℂ)*T₀ v) =
      ∑ j ∈ range (V+1), ((cutWeight p V b j - cutWeight p V b (j+1):ℝ):ℂ)*S j := by
  have hval : ∀ v ∈ Icc 1 V, v.factorization p ∈ range (V+1) := by
    intro v hv
    obtain ⟨hl,hu⟩ := mem_Icc.mp hv
    exact mem_range.mpr ((Nat.factorization_lt _ (Nat.ne_of_gt hl)).trans_le (by omega))
  rw [← sum_fiberwise_of_maps_to (g:=fun v => v.factorization p) hval]
  refine sum_congr rfl fun j _ => ?_
  rw [← valuation_slice hp hw,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hv,hj⟩ := mem_filter.mp hv
  by_cases hz : w v = 0
  · simp [hz]
  rw [hT v hv hz,hj]

private theorem summation_parts (B : ℕ → ℝ) (S : ℕ → ℂ) (J : ℕ) :
    (∑ j ∈ range (J+1), ((B j - B (j+1):ℝ):ℂ)*S j) =
      (∑ j ∈ range (J+1), (B j:ℂ)*CompleteProduct.diff S j) - (B (J+1):ℂ)*S J := by
  simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  rw [sum_range_succ (fun j => (B (j+1):ℂ) * S j),
    sum_range_succ' (fun j => (B j:ℂ)*S j),
    sum_range_succ' (fun j => (B j:ℂ)*CompleteProduct.diff S j)]
  simp only [CompleteProduct.diff,mul_sub,sum_sub_distrib]
  ring

/-- Equation (4.8). The finite range contains all j with pʲ ≤ V. -/
theorem prime_expansion (hp : p.Prime)
    (hw : ∀ d ∈ Icc 1 V, (∑ v ∈ Icc 1 V with d ∣ v, w v) = b d)
    (hT : ∀ v ∈ Icc 1 V, w v ≠ 0 → T₀ v = S (v.factorization p)) :
    (∑ v ∈ Icc 1 V, (w v:ℂ)*T₀ v) =
      ∑ j ∈ range (V+1) with p^j ≤ V, (b (p^j):ℂ) * CompleteProduct.diff S j := by
  have hz : cutWeight p V b (V+1) = 0 := by
    have hlt : V < p^(V+1) := (Nat.lt_succ_self V).trans
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _))
    rw [cutWeight,ite_eq_right hlt.not_ge]
  rw [grouped hp hw hT,summation_parts,hz,Complex.ofReal_zero,zero_mul,sub_zero,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [cutWeight]
  split <;> simp

/-- Equation (4.9) is a finite sum once the local sums have stabilized. -/
theorem star_finite {J : ℕ} (hs : ∀ j, J ≤ j → S j = S J) (p : ℕ) (b : ℕ → ℝ) :
    (∑' j : ℕ, (b (p^j):ℂ)*CompleteProduct.diff S j) =
      ∑ j ∈ range (J+1), (b (p^j):ℂ)*CompleteProduct.diff S j := by
  apply tsum_eq_sum
  intro j hj
  rw [mem_range] at hj
  cases j with
  | zero => omega
  | succ j =>
    rw [CompleteProduct.diff,hs (j+1) (by omega), hs j (by omega),sub_self,mul_zero]

/-- Equation (4.8) for the actual uniform rows of Sections 7 and 8. -/
theorem paired_expansion {k : ℕ} {F : Paired.Family} (g : Paired.Growth k F)
    (h : ℤ[X]) (p : ℕ) [hp : Fact p.Prime] (a m : ℕ)
    (hw : ∀ d ∈ Icc 1 V, (∑ v ∈ Icc 1 V with d ∣ v, w v) = b d) :
    globalC h (Paired.rows F) V w a (p^m) =
      ∑ j ∈ range (V+1) with p^j ≤ V,
        (b (p^j):ℂ)*CompleteProduct.diff (Paired.S h F p a m) j :=
  prime_expansion hp.out hw (fun v _ _ => Paired.T_primary g h v p a m)


open CompleteProduct

/-- The local error (4.14), with the j = 0 term included. -/
def Eρ (ρ : ℝ) (p : ℕ) (b : ℕ → ℝ) (S : ℕ → ℂ) : ℝ :=
  ∑' j : ℕ, (p : ℝ)^((j : ℝ) * ρ) * b (p^j) * ‖diff S j‖

/-- Lemma 4.5 with the two untruncated series in (4.9) and (4.14).
Each local sequence may become constant at a different index. -/
theorem lemma_4_5 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → ℕ} (hp : ∀ i, (P i).Prime) (hinj : Function.Injective P)
    {U : ι → ℕ → ℂ} (hs : ∀ i, ∃ n, ∀ j, n ≤ j → U i j = U i n)
    {V : ℝ} (hV : 0 < V) {ρ : ℝ} (hρ : 0 < ρ)
    (hcrt : ∀ v ∈ Icc 1 ⌊V⌋₊, w v ≠ 0 → T₀ v = ∏ i, U i (v.factorization (P i)))
    (hw : ∀ d ∈ Icc 1 ⌊V⌋₊, (∑ v ∈ Icc 1 ⌊V⌋₊ with d ∣ v, w v) = b d)
    (hb : b 1 = 1) (hn : ∀ d, 0 < d → 0 ≤ b d)
    (hm : ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y → b (x*y) = b x * b y) :
    ‖(∑ v ∈ Icc 1 ⌊V⌋₊, (w v : ℂ) * T₀ v) -
       ∏ i, (∑' j : ℕ, (b (P i ^ j) : ℂ) * diff (U i) j)‖ ≤
      V^(-ρ) * ∏ i, Eρ ρ (P i) b (U i) := by
  choose n h using hs
  let J := max ⌊V⌋₊ (univ.sup n)
  have hj (i : ι) : n i ≤ J := le_max_of_le_right (le_sup (f := n) (mem_univ i))
  have hc (i : ι) (j : ℕ) (hj' : J ≤ j) : U i j = U i J :=
    (h i j ((hj i).trans hj')).trans (h i J (hj i)).symm
  have hmul (j : ι → Fin (J+1)) :
      b (divisor P J j) = ∏ i, b (P i ^ (j i).val) := by
    suffices ∀ t : Finset ι, b (∏ i ∈ t, P i ^ (j i).val) =
        ∏ i ∈ t, b (P i ^ (j i).val) from this univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp [hb]
    | @insert i t hi ih =>
      rw [prod_insert hi, prod_insert hi, hm _ _ (pow_pos (hp i).pos _)
        (prod_pos fun l _ => pow_pos (hp l).pos _) _, ih]
      refine Nat.Coprime.prod_right fun l hl => Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes (hp i) (hp l)).mpr (fun he => hi (hinj he ▸ hl))
  have hterm (i : ι) :
      (∑' j : ℕ, (b (P i ^ j) : ℂ) * diff (U i) j) =
        ∑ j : Fin (J+1), localTerm P U b J i j := by
    rw [star_finite (hc i)]
    exact (Fin.sum_univ_eq_sum_range (fun j => (b (P i ^ j) : ℂ) * diff (U i) j) _).symm
  have herr (i : ι) : Eρ ρ (P i) b (U i) = localError P U b J ρ i := by
    unfold Eρ localError
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      (P i : ℝ)^((j : ℝ) * ρ) * b (P i ^ j) * ‖diff (U i) j‖)]
    apply tsum_eq_sum
    intro j hmem
    rw [mem_range] at hmem
    cases j with
    | zero => omega
    | succ j =>
      rw [diff,hc i (j+1) (by omega),hc i j (by omega),sub_self,norm_zero,mul_zero]
  simp_rw [hterm,herr]
  exact prime_completeproduct P U b J hp hinj V hV (le_max_left _ _) ρ hρ w T₀
    hcrt hw hmul hn

end Intersective.SectionFour
