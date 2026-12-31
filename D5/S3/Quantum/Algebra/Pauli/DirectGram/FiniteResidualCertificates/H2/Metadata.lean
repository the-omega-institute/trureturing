/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H2/Metadata
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite H2_scale_valid consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H2/Metadata.H2_scale_valid
   digest: Exact H2_scale_valid prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Original H2 metadata, using direct array identity and tail-recursive lengths. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem H2_scale_valid : IntegerResidualGenerated.H2.ScaleValid := by
  decide

theorem H2_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.holoGrams[2]!) IntegerResidualGenerated.H2 := by
  unfold DirectBlockAssembly.ResidualCompatible
  exact ⟨rfl, rfl, rfl⟩

theorem H2_gram_extent :
    IntegerResidualGenerated.H2.gramNumerators.size = IntegerResidualGenerated.H2.dimension ^ 2 := by
  change IntegerResidualGenerated.H2.gramNumerators.toList.length = 14 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem H2_factor_extent :
    IntegerResidualGenerated.H2.factorNumerators.size = IntegerResidualGenerated.H2.dimension ^ 2 := by
  change IntegerResidualGenerated.H2.factorNumerators.toList.length = 14 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem H2_residual_extent :
    IntegerResidualGenerated.H2.residualNumerators.size = IntegerResidualGenerated.H2.dimension ^ 2 := by
  change IntegerResidualGenerated.H2.residualNumerators.toList.length = 14 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel


end PauliDirectGramDraft.FiniteResidualCertificates
