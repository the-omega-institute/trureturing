/- GID: D5/S3/Quantum/KineticMoments/TangentialVelocityTests
   generality: G
   mirror-B: D5/B/S3/Quantum/KineticMoments/TangentialVelocityTests
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two tangent derivatives kill the lower velocity tests and give the symmetric stress symbol. -/

module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! The weighted velocity tests used in two integrations by parts. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Quantum.KineticMoments.TangentialVelocityTests

/-- Given a common factor killed by both derivations, two velocity derivatives
annihilate the weighted mass and current tests. Their quadratic test is the
same weight times the symmetric product of the two coordinate directions. -/
theorem weighted_tests {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (alongFirst alongSecond : Derivation K A A) (weight : A) (velocity : I → A)
    (firstDirection secondDirection : I → K)
    (firstWeight : alongFirst weight = 0) (secondWeight : alongSecond weight = 0)
    (firstVelocity : ∀ i, alongFirst (velocity i) = algebraMap K A (firstDirection i))
    (secondVelocity : ∀ i, alongSecond (velocity i) = algebraMap K A (secondDirection i)) :
    alongFirst (alongSecond weight) = 0 ∧
    (∀ i, alongFirst (alongSecond (weight * velocity i)) = 0) ∧
    ∀ i j, alongFirst (alongSecond (weight * (velocity i * velocity j))) =
      weight * algebraMap K A
        (firstDirection i * secondDirection j + secondDirection i * firstDirection j) := by
  have mulRule (D : Derivation K A A) (x y : A) : D (x * y) = x * D y + y * D x := by
    simpa only [smul_eq_mul] using D.leibniz x y
  have firstFactor (x : A) : alongFirst (weight * x) = weight * alongFirst x := by
    rw [mulRule, firstWeight, mul_zero, add_zero]
  have secondFactor (x : A) : alongSecond (weight * x) = weight * alongSecond x := by
    rw [mulRule, secondWeight, mul_zero, add_zero]
  refine ⟨by simp [secondWeight], ?_, ?_⟩
  · intro i
    rw [secondFactor, firstFactor, secondVelocity, Derivation.map_algebraMap, mul_zero]
  · intro i j
    rw [secondFactor, firstFactor, mulRule alongSecond, secondVelocity, secondVelocity,
      map_add, mulRule alongFirst, mulRule alongFirst, firstVelocity, firstVelocity,
      Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp only [map_add, map_mul, mul_zero, zero_add]
    ring

end D5.S3.Quantum.KineticMoments.TangentialVelocityTests
