import Intersective.DilationError
import Intersective.SquareDelta

/-! # Section 3. A Gaussian witness with the paper's dilation weights -/
noncomputable section
open Real Filter Polynomial Finset Squares Squares.UpperConstruction
namespace Intersective.SquareDilation

theorem delta_of_square {N : ℕ} {a₀ : ℝ} {a : ℕ → ℝ}
    (hw : IsSquareWitness (Nat.sqrt N) a₀ a) :
    delta (values (X^2)) N ≤ a₀ := by
  let w := fun m => a (Nat.sqrt m)
  have he (x : ℝ) : cosineSum (freqs (values (X^2)) N) id w a₀ x =
      squarePolynomial (Nat.sqrt N) a₀ a x := by
    have hin : Set.InjOn (fun n : ℕ => n^2) ↑(Icc 1 (Nat.sqrt N)) := by
      intro x _ y _ h
      dsimp only at h
      nlinarith
    rw [square_freqs, cosineSum, sum_image hin]
    simp [w, squarePolynomial]
  exact delta_le (a := w)
    ⟨fun x => by rw [he]; exact hw.1 x, by rw [he]; exact hw.2⟩

def K : ℝ := (2 / √π) * cost + 4

theorem witnesses :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ N : ℕ in atTop,
      (∀ (q a : ℕ) [NeZero q], a.Coprime q → (q:ℝ) ≤ V N →
        InQuarterSector (completeAverage q a ⌊V N⌋₊ (b (sigma c₀ N)))) ∧
      ∃ a₀ : ℝ, ∃ a : ℕ → ℝ, IsSquareWitness (Nat.sqrt N) a₀ a ∧
        0 ≤ a₀ ∧ a₀ ≤ K * saving c₀ N := by
  obtain ⟨c,hc,hr⟩ := choose_quasi_range (by decide : 2 ≤ 2)
    (by norm_num : (0:ℝ) ≤ 16) (by norm_num : (0:ℝ) < 1/32)
  have ht : Tendsto (fun N => cost * saving c N) atTop (nhds 0) := by
    simpa using (decay hc).const_mul cost
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_cut,hr,ht.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < √π/2))] with N D R he
  have h1 : c ≤ 1 := R.hu.trans (by norm_num)
  have herr := D.cost_ratio h1
  have hsmall : analyticError ⌊V N⌋₊ (H N) N ≤ √π * H N / 2 := by
    convert (div_le_iff₀ D.pos).mp (herr.trans he.le) using 1
    ring
  have hs : 0 ≤ sigma c N := by unfold sigma; positivity
  have hv : 1 ≤ ⌊V N⌋₊ := Nat.le_floor (by simpa using D.one)
  have hδ : 0 ≤ 2 * saving c N := by unfold saving; positivity
  refine ⟨fun _ _ _ ha hq => small D R ha hq,?_⟩
  obtain ⟨a₀,a,hw,h0,hb⟩ := finite_witness _ _ _ hv (b_one _) (b_bound hs) D.hH hδ
    (fun q a hq hq' ha => by
      let : NeZero q := ⟨hq.ne'⟩
      exact major D R ha hq') hsmall
  refine ⟨a₀,a,hw,h0,hb.trans ?_⟩
  calc
    _ ≤ (2/√π) * (cost * saving c N) + 2 * (2 * saving c N) := by gcongr
    _ = _ := by unfold K; ring

/-- The square bound, proved using the bilateral Gaussian of Section 3. -/
theorem upper :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      delta (values (X^2)) N ≤ exp (-c * √(log N)) := by
  obtain ⟨c,hc,hw⟩ := witnesses
  have ht := (decay (half_pos hc)).const_mul K
  rw [mul_zero] at ht
  refine ⟨c/128,by positivity,?_⟩
  filter_upwards [hw,ht.eventually (gt_mem_nhds zero_lt_one)] with N hN hsmall
  obtain ⟨a₀,a,ha,_,hb⟩ := hN.2
  refine (delta_of_square ha).trans (hb.trans ?_)
  have hsplit : saving c N = saving (c/2) N * exp (-(c/128) * √(log N)) := by
    unfold saving
    rw [← exp_add]
    congr 1
    ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le hsmall.le

end Intersective.SquareDilation
