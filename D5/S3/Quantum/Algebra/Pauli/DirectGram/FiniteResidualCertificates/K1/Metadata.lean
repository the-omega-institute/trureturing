import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem K1_scale_valid : IntegerResidualGenerated.K1.ScaleValid := by
  decide

theorem K1_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.mixedGrams[1]!) IntegerResidualGenerated.K1 := by
  unfold DirectBlockAssembly.ResidualCompatible
  exact ⟨rfl, rfl, rfl⟩

theorem K1_gram_extent :
    IntegerResidualGenerated.K1.gramNumerators.size = IntegerResidualGenerated.K1.dimension ^ 2 := by
  change IntegerResidualGenerated.K1.gramNumerators.toList.length = 40 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem K1_factor_extent :
    IntegerResidualGenerated.K1.factorNumerators.size = IntegerResidualGenerated.K1.dimension ^ 2 := by
  change IntegerResidualGenerated.K1.factorNumerators.toList.length = 40 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem K1_residual_extent :
    IntegerResidualGenerated.K1.residualNumerators.size = IntegerResidualGenerated.K1.dimension ^ 2 := by
  change IntegerResidualGenerated.K1.residualNumerators.toList.length = 40 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel


end PauliDirectGramDraft.FiniteResidualCertificates
