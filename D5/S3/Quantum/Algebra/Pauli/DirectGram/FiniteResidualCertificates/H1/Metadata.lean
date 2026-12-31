import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Original H1 metadata with exact array identity and tail-recursive lengths. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem H1_scale_valid : IntegerResidualGenerated.H1.ScaleValid := by
  decide

theorem H1_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.holoGrams[1]!) IntegerResidualGenerated.H1 := by
  unfold DirectBlockAssembly.ResidualCompatible
  exact ⟨rfl, rfl, rfl⟩

theorem H1_gram_extent :
    IntegerResidualGenerated.H1.gramNumerators.size = IntegerResidualGenerated.H1.dimension ^ 2 := by
  change IntegerResidualGenerated.H1.gramNumerators.toList.length = 20 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem H1_factor_extent :
    IntegerResidualGenerated.H1.factorNumerators.size = IntegerResidualGenerated.H1.dimension ^ 2 := by
  change IntegerResidualGenerated.H1.factorNumerators.toList.length = 20 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem H1_residual_extent :
    IntegerResidualGenerated.H1.residualNumerators.size = IntegerResidualGenerated.H1.dimension ^ 2 := by
  change IntegerResidualGenerated.H1.residualNumerators.toList.length = 20 ^ 2
  rw [List.length_eq_lengthTR]
  decide +kernel


end PauliDirectGramDraft.FiniteResidualCertificates
