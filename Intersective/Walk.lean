import Intersective.Product

/-! The uniform jump, its Poisson mixture and the independent walks in §§10–12.
Coordinates in ZMod p represent a/p in the circle. -/
open Finset Real Squares.LowerAnalytic Squares.LowerBound
noncomputable section
namespace Intersective
section Walk
variable (p : ℕ) [NeZero p]

def steps : ℕ → ZMod p → ℝ
  | 0, a => if a = 0 then 1 else 0
  | r+1, _ => ∑ b : ZMod p, steps r b * (1 / (p : ℝ))

theorem steps_uniform (r : ℕ) (a : ZMod p) : steps p (r+1) a = 1 / p := by
  induction r generalizing a with
  | zero => simp [steps]
  | succ r ih =>
    rw [steps]
    simp only [ih, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp

def walk (s : ℝ) (a : ZMod p) : ℝ :=
  (if a = 0 then exp (-s) else 0) + (1 - exp (-s)) / p

theorem walk_law (s : ℝ) (a : ZMod p) :
    HasSum (fun r : ℕ => exp (-s) * s^r / (r.factorial : ℝ) * steps p r a) (walk p s a) := by
  have h := ((poisson_weights_hasSum s).mul_right (1 / (p : ℝ))).add
    (hasSum_ite_eq (0 : ℕ) (exp (-s) * (steps p 0 a - 1 / (p : ℝ))))
  convert h using 1
  · funext r
    cases r with
    | zero => simp; ring
    | succ r => simp [steps_uniform]
  · unfold walk
    rw [steps]
    split <;> ring

theorem walk_char (s : ℝ) (m : ℕ) :
    (∑ a : ZMod p, (walk p s a : ℂ) * ZMod.stdAddChar ((m : ZMod p) * a)) =
    if p ∣ m then 1 else Complex.exp (-(s : ℂ)) := by
  have h : ∑ a : ZMod p, ZMod.stdAddChar ((m : ZMod p) * a) =
      if p ∣ m then (p : ℂ) else 0 := by
    simp_rw [mul_comm (m : ZMod p)]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    simp [ZMod.natCast_eq_zero_iff, Nat.cast_ite]
  simp only [walk, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_exp, Complex.ofReal_neg,
    apply_ite Complex.ofReal, Complex.ofReal_zero, add_mul, sum_add_distrib,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_zero, AddChar.map_zero_eq_one,
    mul_one, ← mul_sum, h]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  split <;> field_simp [hp] <;> ring

theorem walk_sum (s : ℝ) : ∑ a : ZMod p, walk p s a = 1 := by
  simpa using congrArg Complex.re (walk_char p s 0)
end Walk

def missing (P : Finset ℕ) (n : ℕ) : ℝ := ((P.filter (fun p => ¬p ∣ n)).card : ℝ)

theorem missing_ge_one {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {n : ℕ} (hn : 0 < n) (hlt : n < ∏ p ∈ P, p) : 1 ≤ missing P n := by
  have h : ∃ p ∈ P, ¬p ∣ n := by
    by_contra! h
    exact hlt.not_ge (Nat.le_of_dvd hn (prod_primes_dvd n (fun p hm => (hp p hm).prime) h))
  obtain ⟨p,hm,hd⟩ := h
  unfold missing
  exact_mod_cast card_pos.mpr ⟨p, mem_filter.mpr ⟨hm,hd⟩⟩

theorem prod_decay (P : Finset ℕ) (n : ℕ) (z : ℂ) :
    (∏ p : ↥P, if p.val ∣ n then (1 : ℂ) else Complex.exp (-z)) =
      Complex.exp (-(missing P n : ℂ) * z) := by
  rw [prod_coe_sort P (fun p => if p ∣ n then (1 : ℂ) else Complex.exp (-z))]
  have h := prod_filter (s := P) (fun p => ¬p ∣ n) (fun _ => Complex.exp (-z))
  simp only [ite_not, prod_const] at h
  rw [← h, ← Complex.exp_natCast_mul]
  simp [missing]

section Independent
variable (P : Finset ℕ) [∀ i : ↥P, Fact i.val.Prime]
  (S : Finset ℕ) (f : ℕ → ℕ) (a : ℕ → ℝ) (a₀ : ℝ)

def posFrac (i : ↥P) (x : ZMod i.val) : ℝ := x.val / (i.val : ℝ)

theorem grid_transform (z : ℂ) (w : (i : ↥P) → ZMod i.val → ℝ)
    (h : ∀ n ∈ S, ∀ i : ↥P, (∑ a : ZMod i.val, (w i a : ℂ) *
      ZMod.stdAddChar ((f n : ZMod i.val) * a)) =
      if i.val ∣ n then 1 else Complex.exp (-z)) :
    ∀ n ∈ S, Complex.exp (-(missing P n : ℂ) * z) =
      ∏ i : ↥P, ∑ x, (w i x : ℂ) * wave (f n) (posFrac P i x) := by
  intro n hn
  rw [← prod_decay]
  exact prod_congr rfl fun i _ => by simpa only [posFrac, wave_grid] using (h n hn i).symm

theorem no_jump (hP : ∀ x, 0 ≤ cosineSum S f a a₀ x)
    (hf : ∀ n ∈ S, ∀ i : ↥P, i.val ∣ f n ↔ i.val ∣ n) (hK : 0 < P.card) :
    exp (-1) * cosineSum S f a a₀ 0 ≤
      (exponentialPolynomial S a (missing P) a₀ ((1 / (P.card : ℝ) : ℝ) : ℂ)).re := by
  let s := 1 / (P.card : ℝ)
  have hs : 0 ≤ 1 - exp (-s) := sub_nonneg.mpr (exp_le_one_iff.mpr (by unfold s; simp))
  let w (i : ↥P) := walk i.val s
  have hw (i : ↥P) (x : ZMod i.val) : 0 ≤ w i x := by
    unfold w walk
    split <;> positivity
  have he := grid_transform P S f s w (by
    intro n hn i
    simp only [w, walk_char, hf n hn i])
  have h := product_average_atom w (posFrac P) S f a (missing P) a₀ s
    (fun i => walk_sum _ _) he hw hP (fun _ => 0) (by simp [posFrac])
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (hP 0)) h
  calc
    exp (-1) = ∏ _ : ↥P, exp (-s) := by
      rw [prod_const, card_univ, Fintype.card_coe, ← exp_natCast_mul]
      congr 1
      unfold s
      field_simp
    _ ≤ _ := prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i _ => by
      simp only [w, walk, ite_true, le_add_iff_nonneg_right]
      positivity

end Independent
end Intersective
