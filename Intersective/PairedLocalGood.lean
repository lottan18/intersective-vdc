import Intersective.PairedLocalTransition

/-!
# The threshold J at a good prime

For n = j−1, the threshold is the valuation of the constant term
in (7.6). The first n at which it reaches m is J. Only S_J can be
left between the vanishing and the full sums.
-/
noncomputable section
open Polynomial Finset
namespace Intersective.Paired
variable {p : ℕ} [hp : Fact p.Prime] {h : ℤ[X]}

namespace Perturbation
variable (D : Perturbation h p)

theorem threshold_increasing : StrictMono D.threshold :=
  strictMono_nat_of_lt_succ fun n => by
    rw [D.threshold_succ]
    exact Nat.lt_add_of_pos_right D.degree_pos

theorem threshold_ge (n : ℕ) : n ≤ D.threshold n := by
  unfold threshold
  exact (Nat.le_add_right n D.e).trans
    ((Nat.le_mul_of_pos_right _ D.degree_pos).trans (Nat.le_add_left _ _))

theorem threshold_cut (m : ℕ) :
    ∃ J ≤ m, (∀ n, J ≤ n → m ≤ D.threshold n) ∧ (∀ n, n < J → D.threshold n < m) := by
  have he : ∃ j, m ≤ D.threshold j := ⟨m,D.threshold_ge _⟩
  exact ⟨Nat.find he,Nat.find_min' he (D.threshold_ge _),
    fun n hn => (Nat.find_spec he).trans (D.threshold_increasing.monotone hn),
    fun n hn => lt_of_not_ge (Nat.find_min he hn)⟩

/-- The only possible exception to (7.5) is at n = 0, with no
preliminary shift. This is precisely the first column of Case 4. -/
structure CurveFirst (h : ℤ[X]) (p : ℕ) [Fact p.Prime] (m : ℕ) (z : ℂ) : Prop where
  large : 2^(4*h.natDegree+12) < p
  real : z.im = 0
  vanish : 1 < m → z = 0
  bound : ‖z‖ ≤ (12*(h.natDegree:ℝ)^2 / Real.sqrt p) * (p:ℝ)^m

theorem curve_first {a m : ℕ} (ha : IsUnit (a : ℤ_[p])) (hm : 0 < m)
    (hlt : 2^(4*h.natDegree+12) < p)
    (hne : (pairSet (h.map (algebraMap ℤ (ZMod p)))).Nonempty)
    (hb : ∀ t : ZMod p, t ≠ 0 →
      ‖pairAverage (h.map (algebraMap ℤ (ZMod p))) t‖ ≤
        12 * (h.natDegree : ℝ)^2 / Real.sqrt p) :
    CurveFirst h p m ((onCurve h p hne).average h p a m) := by
  refine ⟨hlt,onCurve_real ha hm hne,?_,onCurve_bound ha hm hne hb⟩
  intro hm'
  rw [onCurve_average ha hm, ite_eq_right hm'.ne']

variable {a m : ℕ} {U : ℕ → ℂ}

/-- Both alternatives in (7.11), including at j = 1. -/
theorem shape (ha : IsUnit (a : ℤ_[p])) (hm : 0 < m)
    (hcol : ∀ n, 0 < n + D.e → U (n+1) = (D.column n).average h p a m)
    (hfirst : D.e = 0 → D.d = 0 ∧ CurveFirst h p m (U 1)) (n : ℕ) :
    (m ≤ D.threshold n → U (n+1) = (p:ℂ)^m) ∧
      (D.threshold (n+1) < m → U (n+1) = 0) := by
  rcases Nat.eq_zero_or_pos (n+D.e) with he|he
  · have hn : n = 0 := by omega
    have he' : D.e = 0 := by omega
    obtain ⟨hd,hf⟩ := hfirst he'
    subst n
    constructor
    · simp [threshold,hd,he',hm.ne']
    · intro hlt
      exact hf.vanish ((D.threshold_ge 1).trans_lt hlt)
  rw [hcol n he]
  refine ⟨D.full he ha, fun hlt => D.vanish he ha ?_⟩
  rw [D.threshold_succ] at hlt
  exact (Nat.add_le_add_left D.hs _).trans_lt hlt

/-- Cases 2–4 give a real transition value. For p above 2^(4k)
we use the monomial estimate, or the curve estimate at j = 1. -/
theorem good (ha : IsUnit (a : ℤ_[p])) (hm : 0 < m)
    (hcol : ∀ n, 0 < n + D.e → U (n+1) = (D.column n).average h p a m)
    (hfirst : D.e = 0 → D.d = 0 ∧ CurveFirst h p m (U 1)) :
    Good h.natDegree p m U := by
  obtain ⟨J,hJ,hh,hl⟩ := D.threshold_cut m
  have hs := D.shape ha hm hcol hfirst
  refine ⟨J,hJ,fun j hj => (hs j).1 (hh j hj),fun j hj => (hs j).2 (hl (j+1) hj),?_⟩
  intro hj
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rcases Nat.eq_zero_or_pos (n+D.e) with he|he
  · have hn : n = 0 := by omega
    have hf := (hfirst (by omega)).2
    subst n
    exact ⟨hf.real, fun _ => Or.inr ⟨hf.large,hf.bound⟩⟩
  rw [hcol n he]
  refine ⟨D.real he ha m, fun hlarge => Or.inl (D.after_threshold he ha ?_ (hl n (by omega)))⟩
  exact (show h.natDegree ≤ 4*h.natDegree by omega).trans_lt
    (Nat.lt_two_pow_self.trans hlarge)

end Perturbation
end Intersective.Paired
