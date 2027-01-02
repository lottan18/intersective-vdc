import Intersective.DirectCubeDefs
import Intersective.QuasiUpperSupport
import Intersective.QuasiMajorIntegral

/-! # Section 3. The dilation witness and the argument of its integral -/
noncomputable section
open Finset Real Polynomial
namespace Intersective.DirectCube

/-- The sum in Section 3, with n = vx. The integer part is taken only at
the endpoints of the sums. -/
def witness (V Y H θ : ℝ) : ℂ :=
  ∑ v ∈ Icc 1 ⌊V⌋₊, (quasiWeight ⌊V⌋₊ (1/6) v : ℂ) *
    ((v:ℂ) * ∑ x ∈ Icc 1 ⌊Y / v⌋₊, (↑(Real.exp (-(((v:ℝ)*x/H)^3))) : ℂ) *
      quasiPhase (θ * ((v:ℝ)*x)^3))

set_option maxHeartbeats 900000 in
/-- Change variables to the progression 0 + vℤ, retaining the lower cutoff 1. -/
theorem witness_eq (V Y H θ : ℝ) (hY : 0 ≤ Y) :
    witness V Y H θ = quasiB (X^3) intersective 1 V (1/6) Y H θ := by
  refine sum_congr rfl fun v hv => ?_
  have hv0 : 0 < v := (mem_Icc.mp hv).1
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv0
  rw [quasiSum, residue]
  refine congrArg (_ * ·) ?_
  refine congrArg (_ * ·) ?_
  refine sum_bij (fun x _ => v * x) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,hxy⟩ := mem_Icc.mp hx
    have hu := (le_div_iff₀' hv').mp ((Nat.le_floor_iff (by positivity)).mp hxy)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hv0 hx,
      (Nat.le_floor_iff hY).mpr (by simpa only [Nat.cast_mul] using hu)⟩,Nat.mul_mod_right _ _⟩
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hv0 h
  · intro n hn
    obtain ⟨hn,hm⟩ := mem_filter.mp hn
    obtain ⟨x,rfl⟩ := Nat.dvd_of_mod_eq_zero hm
    obtain ⟨hn,hu⟩ := mem_Icc.mp hn
    refine ⟨x,mem_Icc.mpr ⟨by by_contra! h; simp [show x = 0 by omega] at hn, ?_⟩,rfl⟩
    apply (Nat.le_floor_iff (by positivity)).mpr
    exact (le_div_iff₀' hv').mpr (by simpa only [Nat.cast_mul] using (Nat.le_floor_iff hY).mp hu)
  · intro x _
    simp [quasiSmooth]

theorem support (V H : ℝ) (N : ℕ) :
    SupportedReal (values (X^3)) N (witness V (quasiX (X^3) N) H) := by
  have hY : 0 ≤ quasiX (X^3) N := by simp only [quasiX, leadingCoeff_X_pow]; positivity
  rw [show witness V (quasiX (X^3) N) H =
    quasiB (X^3) intersective 1 V (1/6) (quasiX (X^3) N) H from
    funext fun θ => witness_eq _ _ _ θ hY]
  refine quasiB_support _ _ le_rfl ?_ _ _ _
  intro n hn
  obtain ⟨hn,hu⟩ := mem_Icc.mp hn
  have htop := quasiX_power (X^3) (by simp) (by simp) N
  rw [natDegree_X_pow, leadingCoeff_X_pow, Int.cast_one, mul_one] at htop
  have hle := pow_le_pow_left₀ (Nat.cast_nonneg n) ((Nat.le_floor_iff hY).mp hu) 3
  simp only [eval_pow, eval_X]
  exact ⟨by positivity, by exact_mod_cast
    (show (n:ℝ)^3 ≤ (N:ℝ) by linarith [show 0 ≤ (n:ℝ)^3 by positivity])⟩

/-- The cubic integral lies strictly between the rays of arguments ±π/6. -/
theorem integral_arg {H : ℝ} (hH : 0 < H) (η : ℝ) :
    |(quasiIntegral (X^3) H η).arg| < π/6 := by
  let z := QuasiMajor.gammaCoeff (X^3) H η
  have hz : 0 < z.re := QuasiMajor.gammaCoeff_pos _ hH _
  have hne : z ≠ 0 := by intro he; simp [he] at hz
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hz)
  let t := Complex.log z * (↑(-1/(↑(3:ℕ):ℝ)) : ℂ)
  have ht : |t.im| < π/6 := by
    rw [show t = _ from rfl, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_add, Complex.log_im,abs_mul,abs_div,abs_neg,abs_one]
    norm_num
    linarith
  have hb := abs_lt.mp ht
  rw [QuasiMajor.integral_eval _ (by simp) hH η, natDegree_X_pow, Complex.arg_mul_ofReal _
    (Gamma_pos_of_pos (by positivity)), Complex.cpow_def_of_ne_zero hne,
    ← Complex.log_im, Complex.log_exp (by change -π < t.im; linarith [pi_pos])
      (by change t.im ≤ π; linarith [pi_pos])]
  exact ht

end Intersective.DirectCube
