import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem K2_scale_valid : IntegerResidualGenerated.K2.ScaleValid := by
  decide

theorem K2_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.mixedGrams[2]!) IntegerResidualGenerated.K2 := by
  decide

theorem K2_gram_extent :
    IntegerResidualGenerated.K2.gramNumerators.size = IntegerResidualGenerated.K2.dimension ^ 2 := by
  decide

theorem K2_factor_extent :
    IntegerResidualGenerated.K2.factorNumerators.size = IntegerResidualGenerated.K2.dimension ^ 2 := by
  decide

theorem K2_residual_extent :
    IntegerResidualGenerated.K2.residualNumerators.size = IntegerResidualGenerated.K2.dimension ^ 2 := by
  decide


end PauliDirectGramDraft.FiniteResidualCertificates
