import Intersective.RetainedLayers

/-! # Testing the next digit

Keep the original frequencies. At depth d the p-coordinate is at
a/p^(d+1). For a frequency divisible by p^d the Fourier transform
therefore reads the next digit of that frequency. The walk distribution
modulo p is given by `walk_law`.
-/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace Intersective.Retained

def support (S : Finset ℕ) (Q d : ℕ) := S.filter (fun n => Q^d ∣ n)

@[simp] theorem mem_support {S : Finset ℕ} {Q d n : ℕ} :
    n ∈ support S Q d ↔ n ∈ S ∧ Q^d ∣ n := mem_filter

def M (P : Finset ℕ) (d n : ℕ) : ℝ := (P.filter (fun p => ¬ p^(d+1) ∣ n)).card

def point (d p : ℕ) (a : ZMod p) := (a.val : ℝ) / (p:ℝ)^(d+1)

theorem digit_zero {p n d : ℕ} (hd : p^d ∣ n) :
    ((n / p^d : ℕ) : ZMod p) = 0 ↔ p^(d+1) ∣ n := by
  rw [ZMod.natCast_eq_zero_iff,Nat.dvd_div_iff_mul_dvd hd,pow_succ]

theorem wave_point {p n d : ℕ} [NeZero p] (hd : p^d ∣ n) (a : ZMod p) :
    wave n (point d p a) = ZMod.stdAddChar (((n / p^d : ℕ) : ZMod p) * a) := by
  rw [← wave_grid]
  obtain ⟨m,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left m (pow_pos (NeZero.pos p) _)]
  simp only [point,wave,Nat.cast_mul,Nat.cast_pow,pow_succ]
  have hp : (p:ℝ) ≠ 0 := NeZero.ne _
  have ht : (p:ℝ)^d ≠ 0 := pow_ne_zero d hp
  congr 3
  field_simp [hp,ht]

/-- The local walk multiplier at the original frequency. -/
theorem walk_point {p n d : ℕ} [NeZero p] (hd : p^d ∣ n) (s : ℝ) :
    (∑ a : ZMod p, (walk p s a : ℂ) * wave n (point d p a)) =
      if p^(d+1) ∣ n then 1 else Complex.exp (-(s : ℂ)) := by
  simp only [wave_point hd,walk_char,Nat.dvd_div_iff_mul_dvd hd,pow_succ]

theorem local_dvd {P : Finset ℕ} {Q n d : ℕ} (hQ : Q = ∏ p ∈ P, p)
    (hd : Q^d ∣ n) (i : ↥P) : i.val^d ∣ n := by
  have hi : i.val ∣ Q := by rw [hQ]; exact dvd_prod_of_mem (fun p => p) i.property
  exact (pow_dvd_pow_of_dvd hi d).trans hd

theorem product_decay (P : Finset ℕ) (d n : ℕ) (z : ℂ) :
    (∏ i : ↥P, if i.val^(d+1) ∣ n then (1:ℂ) else Complex.exp (-z)) =
      Complex.exp (-(M P d n : ℂ) * z) := by
  rw [prod_coe_sort P (fun p => if p^(d+1) ∣ n then (1:ℂ) else Complex.exp (-z))]
  have h := prod_filter (s := P) (fun p => ¬p^(d+1) ∣ n) (fun _ => Complex.exp (-z))
  simp only [ite_not, prod_const] at h
  rw [← h, ← Complex.exp_natCast_mul]
  simp [M]

section Divisibility
variable {P : Finset ℕ} {Q n d : ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
  (hQ : Q = ∏ p ∈ P, p)

include hp hQ in
theorem next_iff (hd : Q^d ∣ n) {p : ℕ} (hm : p ∈ P) :
    p^(d+1) ∣ n ↔ p ∣ n / Q^d := by
  have hn : ¬ p ∣ Q / p := by rw [hQ]; exact prod_unit P hp p hm
  have hc := ((hp p hm).coprime_iff_not_dvd.mpr hn).pow_right d
  have hdv : p ∣ Q := by rw [hQ]; exact dvd_prod_of_mem (fun p => p) hm
  obtain ⟨r,rfl⟩ := hd
  have hpos : 0 < Q := by rw [hQ]; exact prod_pos (fun p hm => (hp p hm).pos)
  rw [Nat.mul_div_cancel_left r (pow_pos hpos _)]
  conv_lhs => rhs; enter [1,1]; rw [← Nat.mul_div_cancel' hdv]
  rw [mul_pow,mul_assoc,pow_succ,Nat.mul_dvd_mul_iff_left (pow_pos (hp p hm).pos _)]
  exact ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

include hp hQ in
theorem M_eq (hd : Q^d ∣ n) : M P d n = missing P (n / Q^d) := by
  unfold M missing
  congr 2
  exact filter_congr fun _ hm => not_congr (next_iff hp hQ hd hm)

include hp hQ in
theorem M_zero (hd : Q^d ∣ n) : M P d n = 0 ↔ Q^(d+1) ∣ n := by
  rw [M_eq hp hQ hd,missing,Nat.cast_eq_zero,card_eq_zero,filter_eq_empty_iff,pow_succ,
    ← Nat.dvd_div_iff_mul_dvd hd]
  simp only [not_not]
  constructor
  · intro h
    rw [hQ] at h ⊢
    exact prod_primes_dvd _ (fun p hm => (hp p hm).prime) (fun _ hm => h hm)
  · intro h p hm
    exact dvd_trans (by rw [hQ]; exact dvd_prod_of_mem (fun p => p) hm) h

include hp hQ in
theorem decay_limit (hd : Q^d ∣ n) :
    Tendsto (fun s : ℝ => exp (-(M P d n) * s)) atTop
      (𝓝 (if Q^(d+1) ∣ n then 1 else 0)) := by
  split
  · next h => simp only [(M_zero hp hQ hd).mpr h,neg_zero,zero_mul,exp_zero]; exact tendsto_const_nhds
  · next h =>
      have hn : 0 < M P d n :=
        lt_of_le_of_ne (by unfold M; positivity) (Ne.symm (mt (M_zero hp hQ hd).mp h))
      exact tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hn) tendsto_id)

end Divisibility

section Average
variable (P : Finset ℕ) [∀ i : ↥P, Fact i.val.Prime]

abbrev Positions := ∀ i : ↥P, ZMod i.val

def mass (s : ℝ) (x : Positions P) := ∏ i : ↥P, walk i.val s (x i)

def location (d : ℕ) (x : Positions P) := ∑ i : ↥P, point d i.val (x i)

def average (d : ℕ) (s : ℝ) (f : ℝ → ℝ) :=
  ∑ x : Positions P, mass P s x * f (location P d x)

theorem mass_one (s : ℝ) : ∑ x : Positions P, mass P s x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun i : ↥P => walk i.val s)]
  simp [walk_sum]

omit [∀ i : ↥P, Fact i.val.Prime] in
theorem mass_nonneg {s : ℝ} (hs : 0 ≤ s) (x : Positions P) : 0 ≤ mass P s x := by
  have hh : 0 ≤ 1 - exp (-s) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  exact prod_nonneg fun i _ => by unfold walk; split <;> positivity

theorem average_nonneg (d : ℕ) {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ average P d s f := sum_nonneg fun x _ => mul_nonneg (mass_nonneg P hs x) (hf _)

theorem transform {Q n d : ℕ} (hQ : Q = ∏ p ∈ P, p) (hd : Q^d ∣ n) (s : ℝ) :
    (∑ x : Positions P, (mass P s x : ℂ) * wave n (location P d x)) =
      (exp (-(M P d n) * s) : ℂ) := by
  rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,← product_decay]
  unfold mass location
  rw [← convolution_fourier (fun i : ↥P => walk i.val s) (fun i : ↥P => point d i.val)]
  exact prod_congr rfl fun i _ => walk_point (local_dvd hQ hd i) s

end Average
end Intersective.Retained
