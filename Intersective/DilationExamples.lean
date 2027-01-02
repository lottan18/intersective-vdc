import Intersective.DilationPrime
import Intersective.DilationNumbers
import Intersective.DilationValues
import Intersective.DirectCubeDefs

/-! # Section 3. The thresholds in the remark on small denominators -/
noncomputable section
open Real Polynomial
namespace Intersective

namespace DirectCube

theorem cutoff (N : ℕ) : quasiV 3 (quasiX (X^3) N) = ((N:ℝ)/2)^(1/90:ℝ) := by
  rw [quasiV,quasiX,natDegree_X_pow,leadingCoeff_X_pow,Int.cast_one,mul_one,
    ← Real.rpow_mul (by positivity)]
  norm_num

theorem one_le_cutoff {N : ℕ} (hN : 2 ≤ N) : 1 ≤ quasiV 3 (quasiX (X^3) N) := by
  rw [cutoff]
  exact Real.one_le_rpow ((one_le_div (by norm_num)).mpr (by exact_mod_cast hN)) (by norm_num)

theorem seven_le_cutoff_iff (N : ℕ) :
    7 ≤ quasiV 3 (quasiX (X^3) N) ↔ 2 * 7^90 ≤ N := by
  rw [cutoff,one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) (by positivity) (by norm_num),
    show (90:ℝ) = ↑(90:ℕ) by norm_num,Real.rpow_natCast,
    le_div_iff₀ (by norm_num),mul_comm]
  exact_mod_cast Iff.rfl

/-- The threshold 2·7⁹⁰ lies between 2.29·10⁷⁶ and 2.291·10⁷⁶. -/
theorem seven_size :
    2290 * 10^73 < 2 * 7^90 ∧ 2 * 7^90 < 2291 * 10^73 := by norm_num

end DirectCube

namespace Dilation

private theorem floor_pos {x : ℝ} (h : 1 ≤ x) : 0 < ⌊x⌋₊ :=
  (Nat.le_floor_iff (zero_le_one.trans h)).mpr (by simpa)

private theorem ne_one {x : ℝ} (h : x < 0) : (x:ℂ) ≠ 1 := by
  intro he
  have h1 : x = 1 := Complex.ofReal_injective (by rw [Complex.ofReal_one]; exact he)
  linarith

/-- The normalized sum C(2,5)/5 stays at -1/√5 exactly up to the
first occurrence of a multiple of five among the square dilations. -/
theorem squares {N : ℕ} (hN : 2 ≤ N) (σ : ℝ) :
    quasiC (X^2) SquareDilation.square_intersective ⌊SquareDilation.V N⌋₊ σ 2 5 =
      ((-1 / √5 : ℝ) : ℂ) ↔ N < 163434590798497 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hV := SquareDilation.one_le_V hN
  rw [unchanged_iff _ (floor_pos hV) σ 2 (p:=5) (by simpa using five)
      (ne_one (div_neg_of_neg_of_pos (by norm_num) (by positivity))),
    Nat.floor_lt (zero_le_one.trans hV),← not_le, Nat.cast_ofNat,
    SquareDilation.five_le_V_iff, not_le]

/-- The corresponding identity at 3/7 uses the cubic cutoff
V = (N/2)^(1/90). The real number on the right is strictly negative. -/
theorem cubes {N : ℕ} (hN : 2 ≤ N) (σ : ℝ) :
    quasiC (X^3) DirectCube.intersective ⌊quasiV 3 (quasiX (X^3) N)⌋₊ σ 3 7 =
      (((1 + 6*cos (6*π/7))/7:ℝ) : ℂ) ↔ N < 2 * 7^90 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hV := DirectCube.one_le_cutoff hN
  rw [unchanged_iff _ (floor_pos hV) σ 3 (p:=7) (by simpa using seven)
      (ne_one seven_negative), Nat.floor_lt (zero_le_one.trans hV),
    ← not_le, Nat.cast_ofNat, DirectCube.seven_le_cutoff_iff, not_le]

end Dilation
end Intersective
