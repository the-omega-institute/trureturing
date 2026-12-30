import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem H2_scale_valid : IntegerResidualGenerated.H2.ScaleValid := by
  decide

theorem H2_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.holoGrams[2]!) IntegerResidualGenerated.H2 := by
  decide

theorem H2_gram_extent :
    IntegerResidualGenerated.H2.gramNumerators.size = IntegerResidualGenerated.H2.dimension ^ 2 := by
  decide

theorem H2_factor_extent :
    IntegerResidualGenerated.H2.factorNumerators.size = IntegerResidualGenerated.H2.dimension ^ 2 := by
  decide

theorem H2_residual_extent :
    IntegerResidualGenerated.H2.residualNumerators.size = IntegerResidualGenerated.H2.dimension ^ 2 := by
  decide


end PauliDirectGramDraft.FiniteResidualCertificates
