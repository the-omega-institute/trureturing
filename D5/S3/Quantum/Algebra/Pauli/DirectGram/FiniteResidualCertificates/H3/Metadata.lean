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
