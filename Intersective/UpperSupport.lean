import Intersective.Quasi
import Intersective.QuasiMajorDefs

/-! # Collecting equal frequencies in a real part

The progression weights may have either sign and different summands may
give the same frequency. This is the passage from the real part of the
exponential sum to the cosine polynomial in the circle-method criterion.
-/

noncomputable section
open Finset Real
namespace Intersective

def SupportedReal (F : Set ℤ) (N : ℕ) (B : ℝ → ℂ) : Prop :=
  ∃ a : ℕ → ℝ, ∀ θ, cosineSum (freqs F N) id a 0 θ = (B θ).re

theorem supportedReal_sum {ι : Type*} {F : Set ℤ} {N : ℕ} (s : Finset ι)
    (f : ι → ℕ) (c : ι → ℝ) (hf : ∀ i ∈ s, f i ∈ freqs F N) :
    SupportedReal F N (fun θ => ∑ i ∈ s, (c i : ℂ) * quasiPhase (θ * (f i : ℝ))) := by
  refine ⟨fun m => ∑ i ∈ s with f i = m, c i, fun θ => ?_⟩
  simp only [cosineSum, id_eq, zero_add, Complex.re_sum, Complex.re_ofReal_mul, quasiPhase_re]
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]
  ring_nf

theorem SupportedReal.combine {ι : Type*} {F : Set ℤ} {N : ℕ} {s : Finset ι}
    (B : ι → ℝ → ℂ) (c : ι → ℝ) (h : ∀ i ∈ s, SupportedReal F N (B i)) :
    SupportedReal F N (fun θ => ∑ i ∈ s, (c i : ℂ) * B i θ) := by
  unfold SupportedReal at *
  choose! a ha using h
  refine ⟨fun m => ∑ i ∈ s, c i * a i m, fun θ => ?_⟩
  simp only [cosineSum, id_eq, zero_add, Complex.re_sum, Complex.re_ofReal_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← ha i hi, cosineSum, zero_add, mul_sum]
  simp only [id_eq, mul_assoc]

theorem SupportedReal.congr {F : Set ℤ} {N : ℕ} {B B' : ℝ → ℂ}
    (h : SupportedReal F N B) (he : ∀ θ, B θ = B' θ) : SupportedReal F N B' :=
  funext he ▸ h

theorem SupportedReal.bound {F : Set ℤ} {N : ℕ} {B : ℝ → ℂ}
    (h : SupportedReal F N B) {E : ℝ} (hE : 0 ≤ E) (h0 : 0 < (B 0).re)
    (hb : ∀ θ, -E ≤ (B θ).re) : delta F N ≤ E / (B 0).re := by
  obtain ⟨a,ha⟩ := h
  refine normalized_delta _ _ a _ (div_nonneg hE h0.le) (by rwa [ha]) fun θ => ?_
  rw [ha,ha,neg_mul,div_mul_cancel₀ _ h0.ne']
  exact hb θ

end Intersective
