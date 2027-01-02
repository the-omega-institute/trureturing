/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H3/Metadata
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite H3_scale_valid consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H3/Metadata.H3_scale_valid
   digest: Exact H3_scale_valid prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem H3_scale_valid : IntegerResidualGenerated.H3.ScaleValid := by
  decide

theorem H3_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.holoGrams[3]!) IntegerResidualGenerated.H3 := by
  decide

theorem H3_gram_extent :
    IntegerResidualGenerated.H3.gramNumerators.size = IntegerResidualGenerated.H3.dimension ^ 2 := by
  decide

theorem H3_factor_extent :
    IntegerResidualGenerated.H3.factorNumerators.size = IntegerResidualGenerated.H3.dimension ^ 2 := by
  decide

theorem H3_residual_extent :
    IntegerResidualGenerated.H3.residualNumerators.size = IntegerResidualGenerated.H3.dimension ^ 2 := by
  decide


end PauliDirectGramDraft.FiniteResidualCertificates
