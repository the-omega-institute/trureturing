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
