import Intersective.CountingHeight

/-! ## Theorem 3, counting coefficient choices in §9 -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace Intersective.Counting

private def encode {m : ℕ} (a : Fin m → ℤ) : ℤ[X] :=
  ∑ i, monomial i.val (a i)

private lemma coeff_encode {m : ℕ} (a : Fin m → ℤ) (i : Fin m) :
    (encode a).coeff i.val = a i := by
  simp [encode, coeff_monomial, Finsupp.single_apply, Fin.val_inj]

private lemma coeff_encode_high {m : ℕ} (a : Fin m → ℤ) {i : ℕ} (hi : m ≤ i) :
    (encode a).coeff i = 0 := by
  rw [encode, finsetSum_coeff]
  exact sum_eq_zero fun j _ => by
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (ne_of_gt (j.isLt.trans_le hi))]

private lemma encode_injective (m : ℕ) : Function.Injective (@encode m) := by
  intro a b h
  funext i
  rw [← coeff_encode a i, ← coeff_encode b i, h]

/-- All polynomials of degree at most d with coefficients in the interval [-H,H]. -/
def box (d H : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset (fun _ : Fin (d+1) => Icc (-(H : ℤ)) (H : ℤ))).image encode

theorem mem_box {d H : ℕ} {f : ℤ[X]} :
    f ∈ box d H ↔ f.natDegree ≤ d ∧ HeightLE f H := by
  rw [box, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => coeff_encode_high a hi), ?_⟩
    intro i
    by_cases hi : i < d+1
    · let j := (⟨i, hi⟩ : Fin (d+1))
      have hc := mem_Icc.mp (Fintype.mem_piFinset.mp ha j)
      change ((encode a).coeff j.val).natAbs ≤ H
      rw [coeff_encode]
      omega
    · rw [coeff_encode_high a (by omega)]
      simp
  · rintro ⟨hd, hh⟩
    refine ⟨fun i => f.coeff i.val, Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr ?_), ?_⟩
    · have := hh i.val
      omega
    · ext i
      by_cases hi : i < d+1
      · exact coeff_encode (fun j : Fin (d+1) => f.coeff j.val) ⟨i, hi⟩
      · rw [coeff_encode_high _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem card_box (d H : ℕ) : (box d H).card = (2*H+1)^(d+1) := by
  rw [box, card_image_of_injective _ (encode_injective _), Fintype.card_piFinset]
  have he : ((H : ℤ) + 1 + (H : ℤ)).toNat = 2*H+1 := by omega
  simp [Int.card_Icc, he]

/-- The finite set I_k(H) in Theorem 3. -/
def family (k H : ℕ) : Finset ℤ[X] :=
  (box k H).filter fun f => f.natDegree = k ∧ IsIntersective f

theorem mem_family {f : ℤ[X]} {k H : ℕ} :
    f ∈ family k H ↔ f.natDegree = k ∧ HeightLE f H ∧ IsIntersective f := by
  simp only [family, mem_filter, mem_box]
  aesop

/-- Take k coefficients from [1,H], then multiply by X to force an integer root. -/
theorem card_family_lower {k H : ℕ} (hk : 1 ≤ k) : H^k ≤ (family k H).card := by
  let S := Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) (H : ℤ))
  let φ : (Fin k → ℤ) → ℤ[X] := fun a => encode a * X
  have hi : Function.Injective φ := by
    intro a b hab
    exact encode_injective k (mul_right_cancel₀ X_ne_zero hab)
  have hcard : (S.image φ).card = H^k := by
    rw [card_image_of_injective _ hi]
    simp [S, Fintype.card_piFinset, Int.card_Icc]
  rw [← hcard]
  apply card_le_card
  rw [image_subset_iff]
  intro a ha
  have ha' (i : Fin k) : 1 ≤ a i ∧ a i ≤ H :=
    mem_Icc.mp (Fintype.mem_piFinset.mp ha i)
  let j := (⟨k-1, by omega⟩ : Fin k)
  have hj : (encode a).coeff (k-1) ≠ 0 := by
    change (encode a).coeff j.val ≠ 0
    rw [coeff_encode]
    exact ne_of_gt (ha' j).1
  have hne : encode a ≠ 0 := fun h => hj (by rw [h, coeff_zero])
  have hd : (encode a).natDegree = k-1 :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => coeff_encode_high a (by omega)) hj
  rw [mem_family]
  unfold φ
  refine ⟨by rw [natDegree_mul_X hne, hd]; omega, ?_, ?_⟩
  · rintro (_|i)
    · simp
    rw [coeff_mul_X]
    by_cases hi : i < k
    · let t := (⟨i, hi⟩ : Fin k)
      change ((encode a).coeff t.val).natAbs ≤ H
      rw [coeff_encode]
      have := ha' t
      omega
    · rw [coeff_encode_high a (by omega)]
      simp
  · intro q _
    exact ⟨0, by simp⟩

/-- Exact height t and degree at most d. -/
def shell (d t : ℕ) : Finset ℤ[X] := box d t \ box d (t-1)

lemma mem_shell {g : ℤ[X]} {d t : ℕ} (hd : g.natDegree ≤ d) (ht : 1 ≤ t)
    (he : height g = t) : g ∈ shell d t := by
  rw [shell, mem_sdiff, mem_box, mem_box, heightLE_iff, heightLE_iff]
  exact ⟨⟨hd, he.le⟩, fun h => by omega⟩

private lemma power_difference {a b : ℕ} (hab : b ≤ a) (hgap : a ≤ b+2) (d : ℕ) :
    a^(d+1) ≤ b^(d+1) + 2*(d+1)*a^d := by
  induction d with
  | zero => simp; omega
  | succ d ih =>
    calc
      _ = a^(d+1)*a := pow_succ a _
      _ ≤ (b^(d+1)+2*(d+1)*a^d)*a := Nat.mul_le_mul_right a ih
      _ = b^(d+1)*a + 2*(d+1)*a^(d+1) := by ring
      _ ≤ b^(d+1)*(b+2) + 2*(d+1)*a^(d+1) := by gcongr
      _ = b^(d+1+1) + 2*b^(d+1) + 2*(d+1)*a^(d+1) := by ring
      _ ≤ b^(d+1+1) + 2*a^(d+1) + 2*(d+1)*a^(d+1) := by gcongr
      _ = _ := by ring

/-- The difference between two consecutive boxes counts the polynomials with
a coefficient of absolute value exactly t. -/
theorem card_shell_le (d : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (shell d t).card ≤ 2*(d+1)*(3*t)^d := by
  have hs : box d (t-1) ⊆ box d t := by
    intro f hf
    rw [mem_box] at hf ⊢
    exact ⟨hf.1, fun i => (hf.2 i).trans (Nat.sub_le _ _)⟩
  rw [shell, card_sdiff_of_subset hs, card_box, card_box]
  have h := power_difference (a := 2*t+1) (b := 2*(t-1)+1) (by omega) (by omega) d
  calc
    _ ≤ 2*(d+1)*(2*t+1)^d := by omega
    _ ≤ _ := by gcongr; omega

end Intersective.Counting
