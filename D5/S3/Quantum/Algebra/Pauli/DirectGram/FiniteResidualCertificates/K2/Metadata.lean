/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K2/Metadata
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite K2_scale_valid consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K2/Metadata.K2_scale_valid
   digest: Exact K2_scale_valid prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Original K2 metadata; exact full-array equality and tail-recursive extents. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem K2_scale_valid : IntegerResidualGenerated.K2.ScaleValid := by
  decide

theorem K2_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.mixedGrams[2]!) IntegerResidualGenerated.K2 := by
  unfold DirectBlockAssembly.ResidualCompatible
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  change Quartic.Generated.LiteralData.mixedGram2.numerators =
    IntegerResidualGenerated.K2.gramNumerators
  decide +kernel

theorem K2_gram_extent :
    IntegerResidualGenerated.K2.gramNumerators.size = IntegerResidualGenerated.K2.dimension ^ 2 := by
  change IntegerResidualGenerated.K2.gramNumerators.toList.length = 28 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem K2_factor_extent :
    IntegerResidualGenerated.K2.factorNumerators.size = IntegerResidualGenerated.K2.dimension ^ 2 := by
  change IntegerResidualGenerated.K2.factorNumerators.toList.length = 28 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem K2_residual_extent :
    IntegerResidualGenerated.K2.residualNumerators.size = IntegerResidualGenerated.K2.dimension ^ 2 := by
  change IntegerResidualGenerated.K2.residualNumerators.toList.length = 28 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel


end PauliDirectGramDraft.FiniteResidualCertificates
