import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem H1_scale_valid : IntegerResidualGenerated.H1.ScaleValid := by
  decide

theorem H1_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.holoGrams[1]!) IntegerResidualGenerated.H1 := by
  decide

theorem H1_gram_extent :
    IntegerResidualGenerated.H1.gramNumerators.size = IntegerResidualGenerated.H1.dimension ^ 2 := by
  decide

theorem H1_factor_extent :
    IntegerResidualGenerated.H1.factorNumerators.size = IntegerResidualGenerated.H1.dimension ^ 2 := by
  decide

theorem H1_residual_extent :
    IntegerResidualGenerated.H1.residualNumerators.size = IntegerResidualGenerated.H1.dimension ^ 2 := by
  decide


end PauliDirectGramDraft.FiniteResidualCertificates
