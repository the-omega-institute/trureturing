/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFullTraceReflection
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSFullTraceReflection
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: [lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry.PeriodicMPSFullTraceInversion, lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPSAntiunitaryFiber]
   utility: none
   digest: A collective antiunitary fixed projector satisfies weighted trace-invariant equations. -/
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry.PeriodicMPSFullTraceInversion
import D5.S3.Quantum.TensorNetworks.PeriodicMPSAntiunitaryFiber

/-! Projective core invariants on the collective antiunitary fixed locus. -/

set_option autoImplicit false

namespace D5.S3.Quantum.TensorNetworks.PeriodicMPSFullTraceInversion

open PeriodicMPSParentIntersection (TwoSiteSpanning)
open QubitBlochReflection (BlochVector)
open PeriodicMPSAntiunitaryFiber (Core reflectedCore collectiveReflection
  twoSiteSpanning_reflectedCore traceWord_reflectedCore projector_collectiveReflection_eq_iff_phase)
open PeriodicMPSProjectiveCoordinates (projector)
open UniformMPSExpectedDimensionRefutation (traceWord)
open scoped Matrix

/-- A fixed full-state projector on the length-two spanning locus forces the five
weighted core invariants of the reflected core to agree up to a single unit phase. -/
theorem weighted_invariants_of_collectiveReflection_fixed
    (P : Core) (hP : TwoSiteSpanning P) (n : ℕ) (hn : 6 ≤ n)
    (v : BlochVector) (hv : v ⬝ᵥ v = 1)
    (h : projector (collectiveReflection v (traceWord 2 2 n P)) =
      projector (traceWord 2 2 n P)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ WeightedInvariantEq P (reflectedCore v P) z := by
  obtain ⟨b, hb, heq⟩ :=
    (projector_collectiveReflection_eq_iff_phase v hv (traceWord_ne_zero P hP n (by omega))).mp h
  have hb₀ : b ≠ 0 := by
    rintro rfl
    simp at hb
  rw [← traceWord_reflectedCore] at heq
  obtain ⟨z, φ, hz, hφ⟩ := core_eq_smul_algEquiv_of_traceWord_smul P (reflectedCore v P)
    hP (twoSiteSpanning_reflectedCore P hP v hv) n hn b hb₀ heq
  have hnorm : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega : n ≠ 0)).mp
    (by rw [← norm_pow, hz, hb])
  exact ⟨z, hnorm, weightedInvariantEq_of_core_eq P (reflectedCore v P) z φ hφ⟩

end D5.S3.Quantum.TensorNetworks.PeriodicMPSFullTraceInversion
