import Intersective.PrimeError
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # The rational approximation for each d on the minor arcs

We apply Dirichlet approximation to dθ with R equal to the ceiling of
√(N/d). Reduction of the fraction b/(dr) gives the divisibility of the
least common multiple, including when d and q are not coprime.
-/

noncomputable section
open Filter Finset Real
namespace Intersective.Shifted

theorem dirichlet_scaled (θ : ℝ) {R d : ℕ} (hR : 0 < R) (hd : 0 < d) :
    ∃ (a : ℤ) (q r : ℕ), 0 < q ∧ a.natAbs.Coprime q ∧ 0 < r ∧ r ≤ R ∧ d.lcm q ∣ d*r ∧
      |θ - a/(q:ℝ)| ≤ 1 / (d * (r:ℝ) * R) := by
  obtain ⟨b,hb,hr⟩ := Real.exists_rat_abs_sub_le_and_den_le (d*θ) hR
  let c := b / (d:ℚ)
  have e : c = Rat.divInt b.num (d*b.den) := by
    rw [← Rat.intCast_div_eq_divInt]
    unfold c
    nth_rw 1 [← Rat.num_div_den b]
    push_cast
    ring
  have hq : c.den ∣ d*b.den := by
    rw [e]
    have h := Rat.den_dvd b.num ((d:ℤ)*b.den)
    exact_mod_cast h
  refine ⟨c.num,c.den,b.den,c.den_pos,c.reduced,b.den_pos,hr,
    Nat.lcm_dvd (dvd_mul_right _ _) hq,?_⟩
  have hd' : 0 < (d:ℝ) := by positivity
  have hb' : 0 < (b.den:ℝ) := by exact_mod_cast b.den_pos
  rw [← Rat.cast_def, show (c:ℝ) = (b:ℝ)/d by simp [c]]
  rw [show θ - (b:ℝ)/d = (d*θ - b)/d by field_simp, abs_div, abs_of_pos hd']
  refine (div_le_div_of_nonneg_right hb hd'.le).trans ?_
  field_simp
  nlinarith

theorem scaled_approx {N d : ℕ} {H : ℝ} (hN : 0 < N) (hd : 0 < d)
    (hdN : d ≤ N) (_hH : 0 < H) (hHN : H ≤ N) (θ : ℝ) :
    ∃ (a : ℤ) (q r : ℕ), 0 < q ∧ a.natAbs.Coprime q ∧ 0 < r ∧ d.lcm q ∣ d*r ∧
      (d:ℝ) * r ≤ 2 * √((N:ℝ)*d) ∧
      |θ - a/(q:ℝ)| ≤ (N:ℝ)^(-(1/2:ℝ)) ∧
      (r:ℝ) * (1 + H * |θ - a/(q:ℝ)|) ≤ 3 * √((N:ℝ)/d) := by
  let x := √((N:ℝ)/d)
  let R := ⌈x⌉₊
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by positivity
  have hx : 1 ≤ x := Real.one_le_sqrt.mpr ((one_le_div hd0).mpr (by exact_mod_cast hdN))
  have hx0 : 0 < x := by linarith
  have hR : x ≤ R := Nat.le_ceil x
  have hR' : (R:ℝ) ≤ 2*x := by
    have ht : (R:ℝ) < x+1 := Nat.ceil_lt_add_one hx0.le
    linarith
  have hR0 : 0 < R := Nat.cast_pos (α:=ℝ) |>.mp (hx0.trans_le hR)
  obtain ⟨a,q,r,hq,ha,hr,hrR,hM,hη⟩ := dirichlet_scaled θ hR0 hd
  have hr' : (r:ℝ) ≤ R := by exact_mod_cast hrR
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hx2 : (d:ℝ) * x^2 = N := by
    unfold x
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hxN : d*x = √((N:ℝ)*d) := by
    symm
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    nlinarith [congrArg (fun u => u * (d:ℝ)) hx2]
  refine ⟨a,q,r,hq,ha,hr,hM,?_,hη.trans ?_,?_⟩
  · rw [← hxN]
    exact (mul_le_mul_of_nonneg_left (hr'.trans hR') hd0.le).trans_eq (by ring)
  · rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
    apply inv_anti₀ (by positivity)
    calc
      √(N:ℝ) ≤ √((N:ℝ)*d) := Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hd')
      _ = d*x := hxN.symm
      _ ≤ _ := mul_le_mul (le_mul_of_one_le_right hd0.le hr1) hR hx0.le (by positivity)
  · rw [mul_add,mul_one]
    refine (add_le_add (hr'.trans hR') ?_).trans_eq (show 2*x + x = 3*x by ring)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hHN hη (abs_nonneg _) (by positivity))
      (Nat.cast_nonneg r)).trans ?_
    calc
      _ = (N:ℝ) / (d*R:ℝ) := by field_simp
      _ ≤ x := (div_le_iff₀ (by positivity)).mpr (by
        rw [← hx2]
        nlinarith [mul_le_mul_of_nonneg_left hR (show 0 ≤ (d:ℝ)*x by positivity)])

end Intersective.Shifted
