/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Metadata
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite array_extents consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Metadata.array_extents
   digest: Exact array_extents prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly
import D5.S3.Quantum.Algebra.Pauli.DirectGram.SmokeQuarticMetadata

/- Closed certificate source only. No Lean elaboration or kernel acceptance is claimed. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly

/-- Reuse the existing literal metadata certificate instead of rechecking it. -/
theorem array_extents :
    directData.holoGrams.size = 5 ∧ directData.mixedGrams.size = 5 ∧
    directData.holoMaps.size = 256 ∧ directData.mixedMaps.size = 256 ∧
    directData.holoLocations.size = 2278 ∧ directData.mixedLocations.size = 4489 ∧
    directData.sortedPairs.size = 2278 ∧ directData.holoPairsByXor.size = 256 := by
  have h := literal_array_shapes
  unfold checkArrayShape at h
  rw [Bool.and_eq_true_eq_eq_true_and_eq_true] at h
  exact of_decide_eq_true h.1

theorem gram_shapes (r : Fin 5) :
    0 < directData.holoGrams[r.val]!.denominator ∧
    directData.holoGrams[r.val]!.numerators.size =
      directData.holoGrams[r.val]!.dimension ^ 2 ∧
    0 < directData.mixedGrams[r.val]!.denominator ∧
    directData.mixedGrams[r.val]!.numerators.size =
      directData.mixedGrams[r.val]!.dimension ^ 2 := by
  have hs := literal_array_shapes
  unfold checkArrayShape at hs
  rw [Bool.and_eq_true_eq_eq_true_and_eq_true] at hs
  have h := allFin_sound 5 _ hs.2 r
  have h' := of_decide_eq_true h
  simpa only [pow_two] using h'

end PauliDirectGramDraft.FiniteBlockCertificates
