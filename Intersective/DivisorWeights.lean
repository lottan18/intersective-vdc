import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Section 4. Finite Möbius inversion with the order by divisibility
reversed. The same construction applies to both upper bounds. -/
open Finset ArithmeticFunction
noncomputable section
namespace Intersective

def divisorWeight (V : ℕ) (b : ℕ → ℝ) (v : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 V with v ∣ n, (moebius (n/v):ℝ) * b n

theorem divisorWeight_formula (V : ℕ) (b : ℕ → ℝ) {v : ℕ} (hv : 0 < v) :
    divisorWeight V b v = ∑ j ∈ Icc 1 (V/v), (moebius j:ℝ) * b (v*j) := by
  symm
  apply sum_bij (fun j _ => v*j)
  · intro j hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hv h1, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hv).mp h2⟩,dvd_mul_right _ _⟩
  · intro j _ k _ h
    exact Nat.eq_of_mul_eq_mul_left hv h
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    exact ⟨n/v,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hd) hv,
      Nat.div_le_div_right hn2⟩,Nat.mul_div_cancel' hd⟩
  · intro j _
    rw [Nat.mul_div_cancel_left _ hv]

lemma moebius_interval {V n d : ℕ} (hn : n ∈ Icc 1 V) (hd : 0 < d) :
    (∑ v ∈ (Icc 1 V).filter (fun v => d ∣ v) with v ∣ n, (moebius (n/v):ℝ)) =
      if n = d then 1 else 0 := by
  obtain ⟨hn1,hnV⟩ := mem_Icc.mp hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn1
  by_cases h : d ∣ n
  · have hpos := Nat.div_pos (Nat.le_of_dvd hn1 h) hd
    have eq : (∑ j ∈ (n/d).divisors, (moebius j:ℝ)) = if n = d then 1 else 0 := by
      have hh : n / d = 1 ↔ n = d := by
        refine ⟨fun he => ?_,fun he => by rw [he,Nat.div_self hd]⟩
        simpa only [he,one_mul] using (Nat.div_mul_cancel h).symm
      rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply, moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply]
      simp [hh]
    rw [← eq]
    apply sum_bij (fun v _ => n/v)
    · intro v hv
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd h).mpr
        ((mul_dvd_mul_right (mem_filter.mp hv).2 (n/v)).trans (Nat.mul_div_cancel' hv').dvd),
        hpos.ne'⟩
    · intro i hi j hj he
      have hi' := Nat.div_div_self (mem_filter.mp hi).2 hn0
      rw [he, Nat.div_div_self (mem_filter.mp hj).2 hn0] at hi'
      exact hi'.symm
    · intro j hj
      obtain ⟨hj,hj'⟩ := Nat.mem_divisors.mp hj
      have hdj := (Nat.dvd_div_iff_mul_dvd h).mp hj
      have hjn : j ∣ n := dvd_of_mul_left_dvd hdj
      have h' : d ∣ n / j := (Nat.dvd_div_iff_mul_dvd hjn).mpr (by rwa [mul_comm])
      have h1 : 0 < n/j := Nat.div_pos (Nat.le_of_dvd hn1 hjn)
        (Nat.pos_of_dvd_of_pos hj hpos)
      exact ⟨n/j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,(Nat.div_le_self n j).trans hnV⟩,
        h'⟩,Nat.div_dvd_of_dvd hjn⟩,Nat.div_div_self hjn hn0⟩
    · exact fun _ _ => rfl
  · have he : ((Icc 1 V).filter (fun v => d ∣ v)).filter (fun v => v ∣ n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      exact h ((mem_filter.mp hv).2.trans hv')
    rw [he,sum_empty,ite_eq_right (show n ≠ d from fun he => h he.symm.dvd)]

theorem divisorWeight_sum (V : ℕ) (b : ℕ → ℝ) {d : ℕ} (hd : d ∈ Icc 1 V) :
    (∑ v ∈ Icc 1 V with d ∣ v, divisorWeight V b v) = b d := by
  unfold divisorWeight
  simp_rw [sum_filter (p := fun n => _ ∣ n) (f := fun n => (moebius (n/_):ℝ) * b n)]
  rw [sum_comm]
  trans ∑ n ∈ Icc 1 V, if n = d then b n else 0
  · refine sum_congr rfl fun n hn => ?_
    have h := congrArg (fun x : ℝ => x * b n) (moebius_interval hn (mem_Icc.mp hd).1)
    simpa only [sum_mul, sum_filter, ite_mul, one_mul, zero_mul] using h
  · simp [hd]

theorem divisorWeight_one {V : ℕ} (hV : 0 < V) {b : ℕ → ℝ} (hb : b 1 = 1) :
    (∑ v ∈ Icc 1 V, divisorWeight V b v) = 1 := by
  simpa [hb] using divisorWeight_sum V b (mem_Icc.mpr ⟨le_refl 1,hV⟩)

theorem divisorWeight_bound (V : ℕ) {v : ℕ} (hv : 0 < v) {b : ℕ → ℝ}
    (hb : ∀ d, 0 < d → 0 ≤ b d ∧ b d ≤ 1) :
    |divisorWeight V b v| ≤ (V:ℝ) / v := by
  rw [divisorWeight_formula _ _ hv]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 (V/v), (1:ℝ) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨h0,h1⟩ := hb (v*j) (Nat.mul_pos hv (mem_Icc.mp hj).1)
      rw [abs_mul,abs_of_nonneg h0]
      exact (mul_le_of_le_one_left h0 (by exact_mod_cast (abs_moebius_le_one (n := j)))).trans h1
    _ = ((V/v:ℕ):ℝ) := by simp [Nat.card_Icc]
    _ ≤ _ := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self V v

end Intersective
