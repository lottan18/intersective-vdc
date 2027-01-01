import Intersective.PrimePrimitive
import Intersective.PrimePrimitiveBounds
import Intersective.PrimeExplicitIndex

/-! # Subtraction at 2 and assembly of the primitive cases

Use the same zeros and the same constant in the truncated formula at
x and at 2. The constant cancels on subtraction. The remaining endpoint
sum at 2, the half jumps and the logarithms cost O(log² N) uniformly.
-/
noncomputable section
open Finset Filter Real DirichletCharacter
open scoped Classical
namespace Intersective.Shifted

private theorem at_two {q N k : ℕ} {C : ℝ} (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) (hC : 0 < C) (hq : 1 ≤ q) (hqn : q ≤ N)
    (hN : 4 ≤ N) (hl : 1 ≤ log N)
    (ρ : Fin k → ℂ) (c : ℂ) (hρ : RawZeros C q N k ρ)
    (hf : ∀ x : ℝ, 2 ≤ x → x ≤ N →
      ‖halfTwist x χ - (-(∑ i, (x:ℂ)^(ρ i) / (ρ i)) -
        (1/2:ℂ) * (log (x - 1) : ℂ) - (1/2:ℂ) * χ (-1) * (log (x + 1) : ℂ) + c)‖ ≤
      C * (log x + x/N * (log ((q:ℝ) * N * x)) ^ 2)) :
    ExplicitCase (7+20*C) N χ := by
  have hn : 2 ≤ (N:ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hcount (j : ℕ) := (hρ.count hC.le hq hqn hN j).trans
    (mul_le_mul_of_nonneg_right (show 3*C ≤ 7+20*C by linarith) (log_natCast_nonneg N))
  refine ⟨k,ρ,hρ.1,hcount,?_⟩
  intro x hx hxn
  let S (y : ℝ) := ∑ i, (y:ℂ)^(ρ i) / (ρ i)
  have hsub : (∑ i, ((x:ℂ)^(ρ i) - (2:ℂ)^(ρ i)) / (ρ i)) = S x - S 2 := by
    simp only [S,sub_div,sum_sub_distrib,Complex.ofReal_ofNat]
  have he (y : ℝ) (hy : 2 ≤ y) (hyn : y ≤ N) :=
    full_formula_error χ hy hyn hq hqn hl hC (S y) c (hf y hy hyn)
  rw [ite_eq_right hne,sub_zero,hsub]
  change ‖fullTwist x χ + (S x - S 2)‖ ≤ _
  rw [show fullTwist x χ + (S x - S 2) =
    ((fullTwist x χ + S x - c) - (fullTwist 2 χ + S 2 - c)) + fullTwist 2 χ by abel]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (he x hx hxn) (he 2 le_rfl hn)))
    (norm_full_two χ)).trans ?_)
  nlinarith [log_le_log (by norm_num : (0:ℝ) < 2) hn]

/-- The only primitive principal character has modulus one. -/
theorem primitive_of_explicit (hp : PrincipalExplicitInput) (hd : DirichletExplicitInput) :
    PrimitiveExplicitInput := by
  obtain ⟨A,hA,hp'⟩ := hp
  obtain ⟨C,hC,hdir⟩ := hd
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨max A (7+20*C),lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  filter_upwards [hp',eventually_ge_atTop 4,hlog.eventually_ge_atTop 1] with N hP hN hl
  intro M hM hMN χ hprim
  let : NeZero M := ⟨hM.ne'⟩
  by_cases hne : χ = 1
  · subst χ
    have hM1 : M = 1 := (isPrimitive_def _ |>.mp hprim).symm.trans conductor_one
    subst M
    exact hP.mono (le_max_left _ _)
  · have hmn : M ≤ N := Nat.cast_le.mp (hMN.trans (rpow_le_self_of_one_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)))
    obtain ⟨k,ρ,c,hρ,hf⟩ := hdir χ hprim hne N (by omega)
    exact (at_two χ hne hC hM hmn hN hl ρ c hρ hf).mono (le_max_right _ _)

/-- The full truncated input needed by the twisted prime estimate. -/
theorem explicit_of_cases (hp : PrincipalExplicitInput) (hd : DirichletExplicitInput) :
    ExplicitInput :=
  explicit_of_primitive (primitive_of_explicit hp hd)

end Intersective.Shifted
