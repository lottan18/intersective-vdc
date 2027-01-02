import Intersective.SeriesSchmidt

/-!
# Appendix D. Two components through the origin for X³ − Y³

Both components contain the initial point. The arc (t,t) singles out
the linear component and gives p−1 admissible pairs when p > 3.
-/
noncomputable section
open Polynomial Finset
namespace Intersective.CubePairs
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

def line (K : Type) [Field K] : PlanePoly K :=
  MvPolynomial.X 0 - MvPolynomial.X 1

def quad (K : Type) [Field K] : PlanePoly K :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2

theorem factorization :
    coordPoly 0 (X^3 : K[X]) + coordPoly 1 (-(X^3) : K[X]) = line K * quad K := by
  simp only [coordPoly,map_neg,map_pow,aeval_X,line,quad]
  ring

theorem both_at_zero :
    planeEval (line K) (0,0) = 0 ∧ planeEval (quad K) (0,0) = 0 := by
  simp [planeEval,line,quad]

theorem at_path (hp : 3 < p) :
    let T := PowerSeries.X (R:=ZMod p)
    let φ := MvPolynomial.aeval (R:=ZMod p) ![T,T]
    φ (line (ZMod p)) = 0 ∧ φ (quad (ZMod p)) = 3*T^2 ∧ φ (quad (ZMod p)) ≠ 0 := by
  intro T φ
  have h3 : (3:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=3),ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  have he : φ (quad (ZMod p)) = 3*T^2 := by
    simp [φ,quad]
    ring
  rw [he]
  refine ⟨by simp [line,φ],rfl,mul_ne_zero ?_ (pow_ne_zero _ PowerSeries.X_ne_zero)⟩
  intro h
  have hh := congrArg PowerSeries.constantCoeff h
  exact h3 (by simpa [map_ofNat] using hh)

/-- The p−1 points on the line away from (0,0). -/
def linePairs (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  (univ.erase 0).image (fun x => (x,x))

theorem linePairs_card : (linePairs p).card = p-1 := by
  rw [linePairs,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
    card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

def admissible (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  let H₁ : (ZMod p)[X] := X^3
  let H₂ : (ZMod p)[X] := -(X^3)
  univ.filter fun z => H₁.eval z.1 + H₂.eval z.2 = 0 ∧
    H₁.derivative.eval z.1 * H₂.derivative.eval z.2 ≠ 0

theorem linePairs_subset (hp : 3 < p) :
    linePairs p ⊆ admissible p := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hx0 := (mem_erase.mp hx).1
  have h3 : (3:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=3),ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  simp [admissible,hx0]
  exact fun h => h3 (by rw [← show (2:ZMod p)+1 = 3 by ring]; exact h)

theorem count (hp : 3 < p) : p-1 ≤ (admissible p).card := by
  rw [← linePairs_card]
  exact card_le_card (linePairs_subset hp)

end Intersective.CubePairs
