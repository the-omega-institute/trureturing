/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H4/Metadata
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite H4_scale_valid consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H4/Metadata.H4_scale_valid
   digest: Exact H4_scale_valid prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem H4_scale_valid : IntegerResidualGenerated.H4.ScaleValid := by
  decide

theorem H4_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.holoGrams[4]!) IntegerResidualGenerated.H4 := by
  decide

theorem H4_gram_extent :
    IntegerResidualGenerated.H4.gramNumerators.size = IntegerResidualGenerated.H4.dimension ^ 2 := by
  decide

theorem H4_factor_extent :
    IntegerResidualGenerated.H4.factorNumerators.size = IntegerResidualGenerated.H4.dimension ^ 2 := by
  decide

theorem H4_residual_extent :
    IntegerResidualGenerated.H4.residualNumerators.size = IntegerResidualGenerated.H4.dimension ^ 2 := by
  decide


end PauliDirectGramDraft.FiniteResidualCertificates
