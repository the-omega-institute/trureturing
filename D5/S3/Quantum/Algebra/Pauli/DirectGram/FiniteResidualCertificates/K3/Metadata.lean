import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem K3_scale_valid : IntegerResidualGenerated.K3.ScaleValid := by
  decide

theorem K3_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.mixedGrams[3]!) IntegerResidualGenerated.K3 := by
  decide

theorem K3_gram_extent :
    IntegerResidualGenerated.K3.gramNumerators.size = IntegerResidualGenerated.K3.dimension ^ 2 := by
  decide

theorem K3_factor_extent :
    IntegerResidualGenerated.K3.factorNumerators.size = IntegerResidualGenerated.K3.dimension ^ 2 := by
  decide

theorem K3_residual_extent :
    IntegerResidualGenerated.K3.residualNumerators.size = IntegerResidualGenerated.K3.dimension ^ 2 := by
  decide


end PauliDirectGramDraft.FiniteResidualCertificates
