import Intersective.WeightedProgressionsNormalization

/-!
# Section 11. The progression proof of the squarefree factorization

We apply Lemma 4.4 with the weights on the pairs and with the unit
condition included in each periodic function. This proves the
factorization of T directly from the progression formula. The separate
calculation of the principal coefficient is used only for the appendix.
-/
noncomputable section
open Finset
open Intersective.WeightedProgressions
namespace Intersective.Shifted
variable {v p q : ℕ}

theorem T_prime_free [hp : Fact p.Prime] (hv : Squarefree v) (hd : ¬p ∣ v) (a : ℕ) :
    T a p v = S0 p a := by
  have hc (i : ↥v.primeFactors) : ¬(pairClasses v).p i ∣ p := by
    change ¬ i.val ∣ p
    intro h
    have he := (hp.out.dvd_iff_eq (Nat.prime_of_mem_primeFactors i.property).ne_one).mp h
    exact hd (he.symm ▸ (Nat.mem_primeFactors.mp i.property).2.1)
  have hφ : (v.totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hv.ne_zero)).ne'
  rw [T_as_average _ hv,Classes.average_free _ hc, S0, unitMean_eq_sum,
    sum_units (s:=p) (fun y => phase a p (y-1)),sum_filter,
    Nat.totient_mul (hp.out.coprime_iff_not_dvd.mpr hd).symm,Nat.cast_mul]
  unfold unitPhase
  rw [← div_div,div_self hφ,one_div,inv_mul_eq_div]

theorem T_prime_selected [hp : Fact p.Prime] (hv : Squarefree v) (hd : p ∣ v) (a : ℕ) :
    T a p v = S1 p a := by
  let D := pairClasses v
  let i : ↥v.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨hp.out,hd,hv.ne_zero⟩⟩
  let g (t : ZMod p) := unitPhase a p (1+t)
  have hf (x : D.Choice) : D.factor (unitPhase a p) x = (p:ℂ) * g (x i) := by
    have hr := D.residue_mod x i
    let t : ZMod p := x i
    change D.residue x ≡ (1+t).val [MOD p^1] at hr
    rw [pow_one,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val] at hr
    unfold Classes.factor
    have hs : D.step x = v := pairClasses_step hv x
    simp only [hs,(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul,add_zero,hr,
      sum_const,card_univ,ZMod.card,nsmul_eq_mul,g]
    rfl
  have hg : (∑ t, (w p t:ℂ)*g t) = S1 p a := by
    rw [S1_eq_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : IsUnit (1+t)
    · simp only [g,unitPhase,ite_eq_left h,add_sub_cancel_left]
    · have he := not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr h)
      have ht : t = -1 := eq_neg_of_add_eq_zero_right he
      simp [ht,w_neg_one]
  have hφ : (v.totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hv.ne_zero)).ne'
  have hp0 : (p:ℂ) ≠ 0 := NeZero.ne _
  have he : D.average (D.factor (unitPhase a p)) = (p:ℂ) * S1 p a := by
    rw [funext hf,D.coordinate i (fun t => (p:ℂ)*g t),← hg,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [T_as_average _ hv,he,Nat.mul_comm v p,Nat.totient_mul_of_dvd hd,Nat.cast_mul]
  field_simp

/-- The product formula used in the proof of Lemma 11.2. -/
theorem T_prod_progressions {a : ℤ} {A : ℕ → ℕ} (hv : Squarefree v) (hq : Squarefree q)
    (hφ : ∀ x : ZMod q, phase a q x =
      ∏ p ∈ q.primeFactors, phase (A p) p (ZMod.cast x)) :
    T a q v = ∏ p ∈ q.primeFactors, if p ∣ v then S1 p (A p) else S0 p (A p) := by
  let : NeZero q := ⟨hq.ne_zero⟩
  let Q (i : ↥q.primeFactors) := i.val
  let : ∀ i, NeZero (Q i) := fun i => ⟨(Nat.prime_of_mem_primeFactors i.property).ne_zero⟩
  have he : q = ∏ i, Q i :=
    (Nat.prod_primeFactors_of_squarefree hq).symm.trans
      (prod_coe_sort _ (fun p => p)).symm
  have hc : Pairwise (fun i j => (Q i).Coprime (Q j)) := fun i j hij =>
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
      (Nat.prime_of_mem_primeFactors j.property)).mpr (hij ∘ Subtype.ext)
  have hφ' (n : ℕ) : phase a q ((n:ZMod q)-1) =
      ∏ i, phase (A (Q i)) (Q i) ((n:ZMod (Q i))-1) := by
    rw [hφ,← prod_coe_sort]
    refine prod_congr rfl fun i _ => ?_
    have hd := (Nat.mem_primeFactors.mp i.property).2.1
    rw [ZMod.cast_sub hd,ZMod.cast_natCast hd,ZMod.cast_one hd]
  rw [T_multiplicative hv he hc hφ',← prod_coe_sort q.primeFactors]
  refine prod_congr rfl fun i _ => ?_
  let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
  split
  next hd => exact T_prime_selected hv hd _
  next hd => exact T_prime_free hv hd _

theorem exists_factors_progressions {a : ℤ} (_hq : 0 < q) (ha : a.natAbs.Coprime q)
    (hsq : Squarefree q) :
    ∃ S0 S1 : ℕ → ℂ,
      (∀ p ∈ q.primeFactors, ‖S0 p‖ ≤ 2 / (p:ℝ) ∧ ‖S1 p‖ ≤ 4 / (p:ℝ) ∧
        (S1 p).im = 0 ∧ 0 ≤ (S1 p).re) ∧
      ∀ v : ℕ, Squarefree v → T a q v =
        ∏ p ∈ q.primeFactors, if p ∣ v then S1 p else S0 p := by
  obtain ⟨A,hA,hφ⟩ := phase_prod hsq ha
  refine ⟨fun p => S0 p (A p),fun p => S1 p (A p),?_,fun v hv => T_prod_progressions hv hsq hφ⟩
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact ⟨S0_bound (hA p hp), S1_bounds (hA p hp)⟩

theorem exists_factors_principal_progressions {a : ℤ} (_hq : 0 < q) (ha : a.natAbs.Coprime q)
    (hsq : Squarefree q) :
    ∃ S0 S1 : ℕ → ℂ,
      (∀ p ∈ q.primeFactors, ‖S0 p‖ ≤ 2 / (p:ℝ) ∧ ‖S1 p‖ ≤ 4 / (p:ℝ) ∧
        (S1 p).im = 0 ∧ 0 ≤ (S1 p).re) ∧
      (∀ v : ℕ, Squarefree v → T a q v =
        ∏ p ∈ q.primeFactors, if p ∣ v then S1 p else S0 p) ∧
      (∀ d : ℕ, Squarefree d → principal a q d = if d ∣ q then
        ∏ p ∈ q.primeFactors, if p ∣ d then S1 p - S0 p else S0 p
        else 0) := by
  obtain ⟨A,hA,hφ⟩ := phase_prod hsq ha
  refine ⟨fun p => S0 p (A p),fun p => S1 p (A p),?_,
    fun v hv => T_prod_progressions hv hsq hφ,fun d hd => principal_prod hd hsq hφ⟩
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact ⟨S0_bound (hA p hp), S1_bounds (hA p hp)⟩

end Intersective.Shifted
