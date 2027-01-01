import Intersective.RetainedComparison

/-! # One sign function at each bad prime

The function φ is determined once by Dₚ and −Dₚ. Only the points carrying
the weights move with j. Since Lean stores frequencies by magnitude,
a negative choice from h(ℤ) conjugates the whole product.
-/
noncomputable section
open Finset Real Polynomial Squares.LowerAnalytic
namespace Intersective.Retained

variable {h : ℤ[X]} {R : ℕ}

section Local
variable {p : ℕ} [Fact p.Prime] (hd : DigitProperties h R p)

/-- The sign at a bad prime, independent of j and Q. -/
def sign : DigitSign p R :=
  DigitSign.ofDigits (firstDigits h p) 1 hd.1 hd.2

theorem sign_one {u : ZMod p} (hu : u ∈ firstDigits h p) : (sign hd).φ u = 1 :=
  DigitSign.ofDigits_one _ _ _ _ (by rwa [one_mul])

theorem first_plus {n j : ℕ} (hj : 1 ≤ j) (hn : (n:ℤ) ∈ allValues h)
    (hdv : p^j ∣ n) (hu : ((n / p^j : ℕ) : ZMod p) ≠ 0) :
    ((n / p^j : ℕ) : ZMod p) ∈ firstDigits h p := by
  obtain ⟨m,hm⟩ := hn.2
  refine ⟨hu,m,j,((n / p^j : ℕ):ℤ),hj,hm.trans ?_,by rw [Int.cast_natCast]⟩
  exact_mod_cast (Nat.mul_div_cancel' hdv).symm

theorem first_minus {n j : ℕ} (hj : 1 ≤ j) (hn : -(n:ℤ) ∈ allValues h)
    (hdv : p^j ∣ n) (hu : -((n / p^j : ℕ) : ZMod p) ≠ 0) :
    -((n / p^j : ℕ) : ZMod p) ∈ firstDigits h p := by
  obtain ⟨m,hm⟩ := hn.2
  refine ⟨hu,m,j,-((n / p^j : ℕ):ℤ),hj,hm.trans ?_,by rw [Int.cast_neg,Int.cast_natCast]⟩
  rw [mul_neg]
  exact congrArg Neg.neg (by exact_mod_cast (Nat.mul_div_cancel' hdv).symm : (n:ℤ) = _)

/-- The local transform when the stored frequency is itself a value. -/
theorem positive_transform {n j : ℕ} (hj : 1 ≤ j) (hn : (n:ℤ) ∈ allValues h)
    (hdv : p^j ∣ n) (z : ℂ) :
    (∑ a : ZMod p, ((sign hd).wt z.re z.im a : ℂ) * wave n (point j p a)) =
      if p^(j+1) ∣ n then 1 else Complex.exp (-z) := by
  simp only [wave_point hdv]
  simpa only [digit_zero hdv,Complex.re_add_im] using
    ((sign hd).wt_char z.re z.im ((n / p^j : ℕ) : ZMod p)
      (fun hu => sign_one hd (first_plus hj hn hdv hu)))

/-- The same calculation after choosing the negative sign. -/
theorem negative_transform {n j : ℕ} (hj : 1 ≤ j) (hn : -(n:ℤ) ∈ allValues h)
    (hdv : p^j ∣ n) (z : ℂ) :
    starRingEnd ℂ (∑ a : ZMod p, ((sign hd).wt z.re z.im a : ℂ) * wave n (point j p a)) =
      if p^(j+1) ∣ n then 1 else Complex.exp (-z) := by
  simp only [wave_point hdv]
  rw [← wt_transform_neg]
  simpa only [neg_eq_zero,digit_zero hdv,Complex.re_add_im] using
    ((sign hd).wt_char z.re z.im (-((n / p^j : ℕ) : ZMod p))
      (fun hu => sign_one hd (first_minus hj hn hdv hu)))

end Local

section Global
variable {P : Finset ℕ} [∀ i : ↥P, Fact i.val.Prime] {Q N : ℕ} {y : ℝ}
    (hQ : Q = ∏ p ∈ P, p) (hy : ∀ p ∈ P, (p:ℝ) ≤ y) (hR : 0 < R)
    (hd : ∀ p ∈ P, DigitProperties h R p)

include hQ hy hR hd in
theorem sector {j : ℕ} (hj : 1 ≤ j) {a : ℕ → ℝ} {a₀ : ℝ}
    (hP : ∀ x, 0 ≤ retained (freqs (allValues h) N) Q j a a₀ x)
    (hpos : 0 < retained (freqs (allValues h) N) Q j a a₀ 0)
    (z : ℂ) (hz : √((R:ℝ)*y) * |z.im| < z.re) :
    0 < (exponentialPolynomial (support (freqs (allValues h) N) Q j) a (M P j) a₀ z).re := by
  let D (i : ↥P) := sign (hd i.val i.property)
  let w (i : ↥P) := (D i).wt z.re z.im
  have hsec (i : ↥P) : √((R:ℝ)*i.val) * |z.im| ≤ z.re :=
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hy i.val i.property)
      (Nat.cast_nonneg _))) (abs_nonneg _)).trans hz.le
  apply lt_of_lt_of_le (mul_pos (prod_pos (s := univ) (f := fun i => w i 0)
    (fun i _ => (D i).wt_zero_pos hR _ _ (hsec i))) hpos)
  refine product_average_atom_re w (fun i : ↥P => point j i.val) _ id a (M P j) a₀ z
    (fun i => (D i).wt_sum _ _) ?_ (fun i => (D i).wt_nonneg hR _ _ (hsec i))
    hP (fun _ => 0) (by simp [point])
  intro n hn
  obtain ⟨hn,hdv⟩ := mem_support.mp hn
  rw [← product_decay]
  rcases (mem_freqs.mp hn).2 with hplus | hminus
  · exact congrArg Complex.re (prod_congr rfl fun i _ =>
      (positive_transform (hd _ i.property) hj hplus (local_dvd hQ hdv i) z).symm)
  · rw [← Complex.conj_re (∏ i : ↥P, ∑ x, (w i x : ℂ) *
      wave (id n) (point j i.val x)),map_prod]
    exact congrArg Complex.re (prod_congr rfl fun i _ =>
      (negative_transform (hd _ i.property) hj hminus (local_dvd hQ hdv i) z).symm)

end Global
end Intersective.Retained
