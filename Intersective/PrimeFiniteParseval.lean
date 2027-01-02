import Intersective.PrimeResidueCharacters

/-!
# Appendix B. Finite Parseval and the nonunit contribution to (9)

Dirichlet characters see only units. To pass from the unit sum to the
sum over all residue classes we bound the total contribution from
primes dividing the modulus by log M.
-/
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Intersective.Shifted
variable {M : ℕ} [NeZero M]

/-- The unnormalized character sum is φ(M) times the conjugate
of the corresponding Fourier coefficient of the conjugate function. -/
private theorem hat_conjugate (F : ZMod M → ℂ) (χ : DirichletCharacter ℂ M) :
    conj (hat (fun u => conj (F u)) χ) =
      (∑ u : ZMod M, F u * χ u) / (M.totient:ℂ) := by
  have h : ∑ u : (ZMod M)ˣ, F u * χ (u:ZMod M) =
      ∑ u : ZMod M, F u * χ u := by
    rw [sum_units (fun u : ZMod M => F u * χ u)]
    exact sum_subset (filter_subset _ _) fun u hu hn => by
      have hnu : ¬IsUnit u := fun h => hn (mem_filter.mpr ⟨hu,h⟩)
      rw [MulChar.map_nonunit _ hnu,mul_zero]
  simp [hat,unitMean_eq_sum,h]

/-- Parseval on the units with the factor 1/φ(M) from (8). -/
theorem residue_parseval (F : ZMod M → ℂ) :
    (∑ u : ZMod M with IsUnit u, ‖F u‖^2) =
      1 / (M.totient:ℝ) * ∑ χ : DirichletCharacter ℂ M,
        ‖∑ u : ZMod M, F u * χ u‖^2 := by
  have hm : (M.totient:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  have h (χ : DirichletCharacter ℂ M) :
      ‖hat (fun u => conj (F u)) χ‖ = ‖∑ u : ZMod M, F u * χ u‖ / (M.totient:ℝ) := by
    rw [← Complex.norm_conj,hat_conjugate,norm_div,Complex.norm_natCast]
  have hp : (∑ χ : DirichletCharacter ℂ M, ‖hat (fun u => conj (F u)) χ‖^2) =
      (∑ u : ZMod M with IsUnit u, ‖F u‖^2) / M.totient := by
    apply Complex.ofReal_injective
    rw [hat_parseval,unitMean_eq_sum, sum_units (fun u : ZMod M => ((‖conj (F u)‖^2 : ℝ) : ℂ))]
    simp only [Complex.norm_conj,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp_rw [h,div_pow,← sum_div] at hp
  field_simp at hp ⊢
  linarith

/-- A nonunit can contribute only through a prime divisor of M. -/
theorem residue_nonunit (N : ℕ) {H : ℝ} (hH : 0 < H) (η : ℝ) :
    (∑ u : ZMod M with ¬ IsUnit u, ‖residueError N H η u‖) ≤ Real.log M := by
  let T := univ.filter (fun u : ZMod M => ¬ IsUnit u)
  calc
    _ ≤ ∑ u ∈ T, ∑ n ∈ range (N+1) with ((n:ℕ):ZMod M) = u, ‖term H η n‖ := by
      refine sum_le_sum fun u hu => ?_
      rw [residueError,ite_eq_right (mem_filter.mp hu).2,sub_zero]
      exact norm_sum_le _ _
    _ = ∑ n ∈ range (N+1) with ((n:ℕ):ZMod M) ∈ T, ‖term H η n‖ :=
      sum_fiberwise_eq_sum_filter _ T (fun n : ℕ => (n:ZMod M)) _
    _ ≤ ∑ n ∈ range (N+1) with ((n:ℕ):ZMod M) ∈ T, if n.Prime then Real.log n else 0 :=
      sum_le_sum fun n _ => term_norm hH η n
    _ ≤ ∑ n ∈ M.primeFactors, Real.log n := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hn,hp⟩ := mem_filter.mp hn
        have hnu := (mem_filter.mp (mem_filter.mp hn).2).2
        have hd : n ∣ M := by
          simpa only [ZMod.isUnit_iff_coprime,hp.coprime_iff_not_dvd,not_not] using hnu
        exact Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne M⟩
      · exact fun n hn _ => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hn).one_le)
    _ ≤ _ := primeFactors_log_le (NeZero.pos M)

/-- Combine Parseval on the units with the bound for nonunits. -/
theorem residue_error_parseval (N : ℕ) {H : ℝ} (hH : 0 < H) (η : ℝ) :
    (∑ u : ZMod M, ‖residueError N H η u‖^2) ≤
      1 / (M.totient:ℝ) * (∑ χ : DirichletCharacter ℂ M,
        ‖∑ u : ZMod M, residueError N H η u * χ u‖^2) + (Real.log M)^2 := by
  rw [← sum_filter_add_sum_filter_not _ IsUnit, residue_parseval]
  exact add_le_add le_rfl ((sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) (residue_nonunit N hH η) 2))

end Intersective.Shifted
