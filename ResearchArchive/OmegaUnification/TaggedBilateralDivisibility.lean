/- GID: D5/S3/Quantum/AURICOmega/TaggedBilateralDivisibility
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/TaggedBilateralDivisibility
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Central prime tags separate the divisibility guards of invertible normalized integer actions. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Coprime.Basic

/-! Divisibility guards for finite words with radial input and output tags. -/

namespace D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility

open scoped Matrix BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem dvd_mulVec (M : Matrix I I ℤ) (x : I → ℤ) (d : ℤ)
    (h : ∀ j, d ∣ x j) : ∀ i, d ∣ (M *ᵥ x) i := by
  intro i
  rw [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _

private theorem dvd_iff_of_scaled_left_inverse (M L : Matrix I I ℤ) (x : I → ℤ)
    (guard scale : ℤ) (hL : L * M = scale • (1 : Matrix I I ℤ))
    (coprime : IsCoprime guard scale) :
    (∀ i, guard ∣ (M *ᵥ x) i) ↔ (∀ i, guard ∣ x i) := by
  constructor
  · intro h i
    have hproduct := dvd_mulVec L (M *ᵥ x) guard h i
    rw [Matrix.mulVec_mulVec, hL, Matrix.smul_mulVec, Matrix.one_mulVec] at hproduct
    exact coprime.dvd_of_dvd_mul_left (by simpa using hproduct)
  · exact dvd_mulVec M x guard

/-- If the data admit a guard-coprime integer linear readout, the guard tests
only the current radial tag. A coprime output tag does not modify the test. -/
theorem tagged_guard_iff (M L : Matrix I I ℤ) (x coefficients : I → ℤ)
    (guard scale currentTag outputTag : ℤ)
    (hL : L * M = scale • (1 : Matrix I I ℤ))
    (scale_coprime : IsCoprime guard scale) (output_coprime : IsCoprime guard outputTag)
    (data_coprime : IsCoprime guard (∑ i, coefficients i * x i)) :
    (∀ i, guard ∣ outputTag * (M *ᵥ (currentTag • x)) i) ↔ guard ∣ currentTag := by
  constructor
  · intro h
    have hm : ∀ i, guard ∣ (M *ᵥ (currentTag • x)) i :=
      fun i => output_coprime.dvd_of_dvd_mul_left (h i)
    have hx := (dvd_iff_of_scaled_left_inverse M L (currentTag • x) guard scale
      hL scale_coprime).mp hm
    apply data_coprime.dvd_of_dvd_mul_right
    rw [Finset.mul_sum]
    exact Finset.dvd_sum fun i _ => by
      rw [mul_left_comm]
      exact dvd_mul_of_dvd_right (hx i) (coefficients i)
  · intro h i
    have hx : ∀ j, guard ∣ (currentTag • x) j := by
      intro j
      exact dvd_mul_of_dvd_left h (x j)
    exact dvd_mul_of_dvd_right (dvd_mulVec M (currentTag • x) guard hx i) outputTag

end D5.S3.Quantum.AURICOmega.TaggedBilateralDivisibility
