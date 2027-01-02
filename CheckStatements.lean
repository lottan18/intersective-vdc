import Intersective

open Intersective Polynomial Filter

example : QuasiBound (X^2 : ℤ[X]) := by
  apply quasi_upper
  · simp
  · intro q hq
    exact ⟨0, by simp⟩

example : QuasiBound (-(X^3) : ℤ[X]) := by
  apply quasi_upper
  · simp
  · intro q hq
    exact ⟨0, by simp⟩

example (h : ℤ[X]) (hk : 2 ≤ h.natDegree)
    (hi : ∀ q : ℕ, 0 < q → ∃ n : ℤ, (q : ℤ) ∣ h.eval n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      delta {z | z ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ h.eval (n : ℤ) = z} N ≤
        Real.exp (-c * Real.log N ^ ((1:ℝ) / ((h.natDegree:ℝ) * ((h.natDegree:ℝ)-1)))) :=
  quasi_upper h hk hi

example (a : ℕ) : Shifted.C 2 a 2 = 1 :=
  (Shifted.C_prime Nat.prime_two le_rfl a).trans (Shifted.S1_two _)

example (V : ℕ) : Shifted.C V 1 4 = 0 := by
  refine Shifted.average_zero V (fun v hv =>
    Shifted.T_eq_zero (by decide) (by decide) ?_ hv)
  intro hs
  have := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
  exact this (by decide)

example (h : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
    ∀ s : ℂ, 0 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s = 0 → s.re = 1/2)
    (ε : ℝ) (he : 0 < ε) :
    (∀ᶠ N : ℕ in atTop, delta {z | ∃ p : ℕ, p.Prime ∧ z = (p : ℤ)-1} N ≤
        (N:ℝ)^(-(1/7:ℝ)+ε)) ∧
    (∀ᶠ N : ℕ in atTop, (D {z | ∃ p : ℕ, p.Prime ∧ z = (p : ℤ)-1} N : ℝ) ≤
        (N:ℝ)^(6/7+ε)) :=
  ⟨Paper.theorem_4 h ε he, Paper.corollary_1_3_iv h ε he⟩

/- Test the symmetry criterion with both paths and the frequency set expanded. -/
example (h : ℤ[X]) (hk : 0 < h.natDegree) :
    (∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      delta {z | z ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ h.eval (n : ℤ) = z} N ≤ A * (N:ℝ)^(-c)) ↔
    (∀ q : ℕ, 0 < q → ∃ n : ℤ, (q : ℤ) ∣ h.eval n) ∧
      ∃ P : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P < p → ∃ f g : PowerSeries ℤ_[p],
        aeval (PowerSeries.constantCoeff f) h = 0 ∧
        aeval (PowerSeries.constantCoeff g) h = 0 ∧
        aeval f h = -aeval g h ∧ aeval f h ≠ 0 :=
  strong_vdc_characterization hk

/- The non-examples in the introduction and §6. -/
example : ¬ SeriesSymmetry (X^2 : ℤ[X]) := Examples.square_no_symmetry X

example :
    Counting.IsIntersective (X^2 * (C (3:ℤ) * X + 1)) ∧
    SeriesSymmetry (X^2 * (C (3:ℤ) * X + 1)) ∧
    ¬ SeriesStrongSymmetry (X^2 * (C (3:ℤ) * X + 1)) := by
  simpa [cubic] using cubic_three_example

example (h : ℤ[X]) (hk : 2 ≤ h.natDegree)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], ∃ f g : PowerSeries ℤ_[p],
      aeval (PowerSeries.constantCoeff f) h = 0 ∧
      aeval (PowerSeries.constantCoeff g) h = 0 ∧
      aeval f h = -aeval g h ∧ aeval f h ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop, delta (values h) N ≤
      A * (N:ℝ)^(-(1 / (32 * (h.natDegree:ℝ)^4))) :=
  Paper.theorem_2 hk hs

example (h : ℤ[X]) (hd : h.natDegree = 3)
    (hi : ∀ q : ℕ, 0 < q → ∃ n : ℤ, (q : ℤ) ∣ h.eval n) :
    ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      delta (values h) N ≤ A * (N:ℝ)^(-c) :=
  Paper.corollary_1_1 hd hi

/- Corollary 1.2 has the same exponent as Theorem 2. -/
example (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h)
    (hs : (h.map (Int.castRingHom ℂ)).Separable) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      delta (values h) N ≤ A * (N:ℝ)^(-(1 / (32 * (h.natDegree:ℝ)^4))) :=
  Paper.corollary_1_2 hk hi hs

/- Corollary 1.3(i)–(iii) is independent of the GRH argument in part (iv). -/
example (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h) :
    (SeriesSymmetry h → ∃ c : ℝ, 0 < c ∧ DiffBound h c) ∧
    (SeriesStrongSymmetry h → DiffBound h (1 / (32 * (h.natDegree:ℝ)^4))) ∧
    (h.natDegree = 3 → ∃ c : ℝ, 0 < c ∧ DiffBound h c) :=
  Paper.corollary_1_3 hk hi

example (a : ℕ) : Shifted.C 3 a 3 = 1 :=
  (Shifted.C_prime Nat.prime_three le_rfl a).trans (Shifted.S1_three _)

example (V : ℕ) (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : a.natAbs.Coprime q)
    (hs : ¬Squarefree q) : Shifted.C V a q = 0 :=
  Shifted.average_zero V (fun _ hv => Shifted.T_eq_zero hq ha hs hv)

/- Check that the two cardinalities in Theorem 3 are over precisely the
   indicated coefficient box and that the numerator counts simple roots. -/
example (f : ℤ[X]) (k H : ℕ) :
    f ∈ Counting.family k H ↔ f.natDegree = k ∧
      (∀ i : ℕ, (f.coeff i).natAbs ≤ H) ∧
      ∀ q : ℕ, 0 < q → ∃ n : ℤ, (q : ℤ) ∣ f.eval n :=
  Counting.mem_family

example (f : ℤ[X]) (k H : ℕ) (hk : 2 ≤ k) :
    f ∈ Counting.simpleFamily k H ↔ f ∈ Counting.family k H ∧
      (f.map (Int.castRingHom ℂ)).roots.Nodup := by
  classical
  rw [Counting.simpleFamily, Finset.mem_filter]
  apply and_congr_right
  intro hf
  apply Counting.isSimple_iff_nodup
  have hd := (Counting.mem_family.mp hf).1
  rintro rfl
  simp at hd
  omega

example (k : ℕ) (hk : 2 ≤ k) :
    (fun H : ℝ => ((Counting.simpleFamily k ⌊H⌋₊).card : ℝ) /
      (Counting.family k ⌊H⌋₊).card - 1) =O[atTop] (fun H : ℝ => 1 / H) :=
  Paper.theorem_3 k hk

/- Check both bounds in the failure case, with the logarithms expanded. -/
open Real in
example (h : ℤ[X]) (hk : 2 ≤ h.natDegree)
    (hi : ∀ q : ℕ, 0 < q → ∃ n : ℤ, (q : ℤ) ∣ h.eval n) (hs : ¬SeriesSymmetry h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      exp (-C * (log N) ^ ((2:ℝ)/3)) ≤ delta (values h) N ∧
      delta (values h) N ≤ exp (-c * log N ^ ((1:ℝ) /
        ((h.natDegree:ℝ)*((h.natDegree:ℝ)-1)))) := by
  obtain ⟨c,C,_,_,hc,hC,-,-,hb⟩ := Paper.theorem_1 hk hi
  exact ⟨c,C,hc,hC,hb.mono fun _ hN => hN.1 hs⟩

/- The ceiling in the minor arc approximation does not enter the arc widths.
   The real quantity V is squared before any integer cutoff is taken. -/
example (N : ℕ) (θ : ℝ) :
    Shifted.Major (Shifted.height N) θ ↔
      let H := (⌊(N:ℝ) / Real.log N ^ 2⌋₊ : ℝ)
      ∃ (a : ℤ) (q : ℕ), 0 < q ∧ a.natAbs.Coprime q ∧
        (q:ℝ) * (1 + H * |θ - a/(q:ℝ)|) ≤ (H ^ (1/7 : ℝ)) ^ 2 := Iff.rfl

/- Both the range of N and the frequency set in Theorem 5 are explicit. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
    c / (Real.sqrt N * Real.log (2 * N : ℝ)) ≤
      delta {z | ∃ p : ℕ, p.Prime ∧ z = (p:ℤ)-1} N :=
  Paper.theorem_5

example (N : ℕ) (hN : 1 ≤ N) :
    (1:ℝ) / 128 / (Real.sqrt N * Real.log (2 * N : ℝ)) ≤
      delta {z | ∃ p : ℕ, p.Prime ∧ z = (p:ℤ)-1} N :=
  shifted_lower_explicit N hN

/- Compare the fixed-triple test quoted from the 14 October research draft
   with the positive-input power saving. The triple is chosen after σ.
   The automorphisms below act on the algebraic closure of ℚ. -/
open Intersective.Galois in
example (h : ℤ[X]) (hk : 0 < h.natDegree) (hi : Counting.IsIntersective h) :
    (∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      delta (values h) N ≤ A * (N:ℝ)^(-c)) ↔
    ∀ σ : Closure ≃ₐ[ℚ] Closure, ∃ z w t : Closure,
      σ z = z ∧ σ w = w ∧ σ t = t ∧
      let H := h.map (algebraMap ℤ Closure)
      let r := H.rootMultiplicity z
      let s := H.rootMultiplicity w
      aeval z h = 0 ∧ aeval w h = 0 ∧ t ≠ 0 ∧
      t ^ Nat.gcd r s = -derivativeQuotient h z r / derivativeQuotient h w s := by
  have hn : h ≠ 0 := by rintro rfl; simp at hk
  change StrongVdC h ↔ FixedTriples h
  rw [strong_vdc_characterization hk, and_iff_right hi,
    seriesSymmetry_iff, fixed_triples_iff_symmetry hn]
