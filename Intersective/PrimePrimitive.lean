import Intersective.PrimeExplicitSpecs
import Intersective.PrimeBHDefs

/-! # Reduction of the truncated formula to primitive characters

An induced character differs from its primitive character only at
integers sharing a prime with the modulus M. The contributing prime
powers through N all divide M^⌊log N / log 2⌋. The divisor identity
for the von Mangoldt function bounds the resulting error by O(log² N).
-/
noncomputable section
open Finset Filter Real DirichletCharacter
open ArithmeticFunction hiding log
open scoped Classical
namespace Intersective.Shifted

def PrimitiveExplicitInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 0 < M →
    (M:ℝ) ≤ (N:ℝ)^(2/3:ℝ) → ∀ χ : DirichletCharacter ℂ M,
      χ.IsPrimitive → ExplicitCase C N χ

theorem ExplicitCase.mono {N M : ℕ} {C D : ℝ} {χ : DirichletCharacter ℂ M}
    (h : ExplicitCase C N χ) (hCD : C ≤ D) : ExplicitCase D N χ := by
  obtain ⟨k,ρ,hρ,hcount,hmain⟩ := h
  exact ⟨k,ρ,hρ,fun j => (hcount j).trans (mul_le_mul_of_nonneg_right hCD
    (log_natCast_nonneg _)),fun x hx hxn => (hmain x hx hxn).trans
    (mul_le_mul_of_nonneg_right hCD (sq_nonneg _))⟩

private theorem exception_dvd {N M n : ℕ} (hM : 0 < M) (hn : n ≤ N)
    (hΛ : vonMangoldt n ≠ 0) (hcop : ¬ n.Coprime M) :
    n ∈ (M ^ ⌊log N / log 2⌋₊).divisors := by
  obtain ⟨p,e,hp,_,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hΛ)
  have hpM : p ∣ M := by
    by_contra h
    exact hcop ((hp.coprime_iff_not_dvd.mpr h).pow_left e)
  have htwo : (2:ℝ)^e ≤ N := by
    exact_mod_cast (Nat.pow_le_pow_left hp.two_le e).trans hn
  have he : e ≤ ⌊log N / log 2⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)), ← log_pow]
    exact log_le_log (by positivity) htwo
  exact Nat.mem_divisors.mpr ⟨(pow_dvd_pow_of_dvd hpM e).trans (Nat.pow_dvd_pow M he),
    pow_ne_zero _ hM.ne'⟩

theorem primitive_twist_error {M N : ℕ} (hM : 0 < M) (hmn : M ≤ N)
    (χ : DirichletCharacter ℂ M) {x : ℝ} (hxn : x ≤ N) :
    ‖(∑ n ∈ Icc 0 ⌊x⌋₊, (vonMangoldt n:ℂ) * χ n) -
      ∑ n ∈ Icc 0 ⌊x⌋₊, (vonMangoldt n:ℂ) * χ.primitiveCharacter n‖ ≤
        (2/log 2) * (log N)^2 := by
  let L := ⌊log N / log 2⌋₊
  let s := Icc 0 ⌊x⌋₊
  let t := (M^L).divisors
  have hbound (n : ℕ) (hn : n ∈ s) :
      ‖(vonMangoldt n:ℂ) * χ n - (vonMangoldt n:ℂ) * χ.primitiveCharacter n‖ ≤
      if n ∈ t then 2 * vonMangoldt n else 0 := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    split_ifs with ht
    · rw [mul_comm (2:ℝ)]
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      exact (norm_sub_le _ _).trans ((add_le_add (χ.norm_le_one _)
        (χ.primitiveCharacter.norm_le_one _)).trans_eq (by norm_num))
    · by_cases hz : vonMangoldt n = 0
      · simp [hz]
      have hnN : n ≤ N := (mem_Icc.mp hn).2.trans (by simpa using Nat.floor_mono hxn)
      have hc : n.Coprime M := by
        by_contra h
        exact ht (exception_dvd hM hnN hz h)
      have happ := χ.primitiveCharacter_apply_of_isCoprime
        (a := (n:ℤ)) (Nat.isCoprime_iff_coprime.mpr hc)
      simp only [Int.cast_natCast] at happ
      simp [happ]
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hbound).trans ?_)
  rw [← sum_filter, ← mul_sum]
  have hsub : s.filter (fun n => n ∈ t) ⊆ t := fun n hn => (mem_filter.mp hn).2
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun n => vonMangoldt n) hsub
    (fun _ _ _ => vonMangoldt_nonneg)
  have hMlog : log M ≤ log N := log_le_log (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr hmn)
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hL : (L:ℝ) ≤ log N / log 2 := Nat.floor_le (div_nonneg (log_natCast_nonneg _) h2.le)
  unfold t at hsum
  rw [vonMangoldt_sum, Nat.cast_pow, log_pow] at hsum
  exact (mul_le_mul_of_nonneg_left
    (hsum.trans (mul_le_mul hL hMlog (log_natCast_nonneg _) (by positivity)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem explicit_of_primitive : PrimitiveExplicitInput → ExplicitInput := by
  rintro ⟨C,hC,hmain⟩
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨C + 2/log 2,by positivity,?_⟩
  filter_upwards [hmain,eventually_ge_atTop 1] with N hm hN
  intro M hM hMN χ
  let : NeZero M := ⟨hM.ne'⟩
  have hq : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hM
  have hqM := Nat.le_of_dvd hM χ.conductor_dvd_level
  have hmn : M ≤ N := Nat.cast_le.mp (hMN.trans (rpow_le_self_of_one_le
    (by exact_mod_cast hN) (by norm_num)))
  obtain ⟨k,ρ,hρ,hcount,hformula⟩ := hm χ.conductor hq
    ((Nat.cast_le.mpr hqM).trans hMN) χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  have hprincipal : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    constructor
    · intro ht
      simpa only [ht, map_one] using χ.changeLevel_primitiveCharacter.symm
    · rintro rfl
      exact primitiveCharacter_one
  refine ⟨k,ρ,hρ,fun j => (hcount j).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (log_natCast_nonneg _)),?_⟩
  intro x hx hxN
  have h := hformula x hx hxN
  simp only [hprincipal] at h
  have ht := primitive_twist_error hM hmn χ hxN
  rw [add_mul]
  refine le_trans ?_ (add_le_add h ht)
  refine le_trans ?_ (norm_add_le _ _)
  apply le_of_eq
  congr 1
  abel

end Intersective.Shifted
