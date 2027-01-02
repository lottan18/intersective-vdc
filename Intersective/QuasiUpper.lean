import Intersective.QuasiUpperArcs
import Intersective.QuasiMinorAverage
import Intersective.Bourgain

/-! # The quasipolynomial upper bound for intersective polynomials

In degree k ≥ 3 the minor arc estimate follows from the critical
Vinogradov mean value theorem in degree k−1. In degree two we use
the classical Weyl inequality. Both estimates are proved in Lean.
-/
noncomputable section
open Polynomial
namespace Intersective

theorem quasi_inputs_of_bourgain (h : ℤ[X]) (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (hb : BourgainWeyl h.natDegree) :
    QuasiInputs h := by
  rcases lt_or_ge 0 h.leadingCoeff with ha | ha
  · exact quasi_inputs_of_minor h hk ha hi (quasi_minor_average h hk ha hi hb)
  have hh : h ≠ 0 := by rintro rfl; simp at hk
  have ha' : 0 < (-h).leadingCoeff := by
    rw [leadingCoeff_neg, neg_pos]
    exact ha.lt_of_ne (leadingCoeff_ne_zero.mpr hh)
  have hi' : Counting.IsIntersective (-h) := by
    intro q hq
    obtain ⟨n,hn⟩ := hi q hq
    exact ⟨n,by rwa [eval_neg, dvd_neg]⟩
  have hk' : 2 ≤ (-h).natDegree := by simpa only [natDegree_neg] using hk
  have hb' : BourgainWeyl (-h).natDegree := by simpa only [natDegree_neg] using hb
  have hneg := quasi_inputs_of_minor (-h) hk' ha' hi'
    (quasi_minor_average (-h) hk' ha' hi' hb')
  simpa only [QuasiInputs, natDegree_neg, freqs_values_neg] using hneg

/-- Section 5, with the Weyl inequality stated as a hypothesis. -/
theorem quasi_upper_of_bourgain (h : ℤ[X]) (hk : 2 ≤ h.natDegree)
    (hi : Counting.IsIntersective h) (hb : BourgainWeyl h.natDegree) :
    QuasiBound h :=
  quasi_bound h hk (quasi_inputs_of_bourgain h hk hi hb)

/-- All the inputs to the circle-method criterion for the Section 5 progressions. -/
theorem quasi_inputs (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h) :
    QuasiInputs h :=
  quasi_inputs_of_bourgain h hk hi (bourgainWeyl hk)

/-- The Section 5 estimate, for every intersective polynomial of degree at least two. -/
theorem quasi_upper (h : ℤ[X]) (hk : 2 ≤ h.natDegree) (hi : Counting.IsIntersective h) :
    QuasiBound h :=
  quasi_bound h hk (quasi_inputs h hk hi)

end Intersective
