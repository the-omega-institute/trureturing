/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K1/Metadata
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite K1_scale_valid consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K1/Metadata.K1_scale_valid
   digest: Exact K1_scale_valid prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem K1_scale_valid : IntegerResidualGenerated.K1.ScaleValid := by
  decide

theorem K1_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.mixedGrams[1]!) IntegerResidualGenerated.K1 := by
  unfold DirectBlockAssembly.ResidualCompatible
  exact ⟨rfl, rfl, rfl⟩

theorem K1_gram_extent :
    IntegerResidualGenerated.K1.gramNumerators.size = IntegerResidualGenerated.K1.dimension ^ 2 := by
  change IntegerResidualGenerated.K1.gramNumerators.toList.length = 40 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem K1_factor_extent :
    IntegerResidualGenerated.K1.factorNumerators.size = IntegerResidualGenerated.K1.dimension ^ 2 := by
  change IntegerResidualGenerated.K1.factorNumerators.toList.length = 40 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem K1_residual_extent :
    IntegerResidualGenerated.K1.residualNumerators.size = IntegerResidualGenerated.K1.dimension ^ 2 := by
  change IntegerResidualGenerated.K1.residualNumerators.toList.length = 40 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel


end PauliDirectGramDraft.FiniteResidualCertificates
