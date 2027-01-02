/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K3/Metadata
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite K3_scale_valid consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K3/Metadata.K3_scale_valid
   digest: Exact K3_scale_valid prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Original K3 metadata with exact array identity and tail-recursive lengths. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem K3_scale_valid : IntegerResidualGenerated.K3.ScaleValid := by
  decide

theorem K3_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.mixedGrams[3]!) IntegerResidualGenerated.K3 := by
  unfold DirectBlockAssembly.ResidualCompatible
  exact ⟨rfl, rfl, rfl⟩

theorem K3_gram_extent :
    IntegerResidualGenerated.K3.gramNumerators.size = IntegerResidualGenerated.K3.dimension ^ 2 := by
  change IntegerResidualGenerated.K3.gramNumerators.toList.length = 18 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem K3_factor_extent :
    IntegerResidualGenerated.K3.factorNumerators.size = IntegerResidualGenerated.K3.dimension ^ 2 := by
  change IntegerResidualGenerated.K3.factorNumerators.toList.length = 18 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem K3_residual_extent :
    IntegerResidualGenerated.K3.residualNumerators.size = IntegerResidualGenerated.K3.dimension ^ 2 := by
  change IntegerResidualGenerated.K3.residualNumerators.toList.length = 18 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel


end PauliDirectGramDraft.FiniteResidualCertificates
