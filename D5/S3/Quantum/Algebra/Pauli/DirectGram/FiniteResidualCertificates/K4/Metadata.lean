/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K4/Metadata
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite K4_scale_valid consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K4/Metadata.K4_scale_valid
   digest: Exact K4_scale_valid prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem K4_scale_valid : IntegerResidualGenerated.K4.ScaleValid := by
  decide

theorem K4_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.mixedGrams[4]!) IntegerResidualGenerated.K4 := by
  decide

theorem K4_gram_extent :
    IntegerResidualGenerated.K4.gramNumerators.size = IntegerResidualGenerated.K4.dimension ^ 2 := by
  decide

theorem K4_factor_extent :
    IntegerResidualGenerated.K4.factorNumerators.size = IntegerResidualGenerated.K4.dimension ^ 2 := by
  decide

theorem K4_residual_extent :
    IntegerResidualGenerated.K4.residualNumerators.size = IntegerResidualGenerated.K4.dimension ^ 2 := by
  decide


end PauliDirectGramDraft.FiniteResidualCertificates
