import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.GramCompatibility

/-! K0 source-only metadata using unchanged actual Gram, factor and residual arrays. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem K0_scale_valid :
    IntegerResidualGenerated.K0.ScaleValid := by
  decide +kernel

theorem K0_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.mixedGrams[0]!) IntegerResidualGenerated.K0 := by
  unfold DirectBlockAssembly.ResidualCompatible
  refine ⟨rfl, rfl, ?_⟩
  exact K0Queries.mixed0_actual_gram_identity

theorem K0_gram_extent :
    IntegerResidualGenerated.K0.gramNumerators.size = IntegerResidualGenerated.K0.dimension ^ 2 := by
  change IntegerResidualData.k0Gram.size = 67 ^ 2
  simp only [IntegerResidualData.k0Gram, Array.size_append, K0Queries.k0Gram_rows000_size,
    K0Queries.k0Gram_rows032_size, K0Queries.k0Gram_rows064_size]
  decide +kernel

theorem K0_factor_extent :
    IntegerResidualGenerated.K0.factorNumerators.size = IntegerResidualGenerated.K0.dimension ^ 2 := by
  change IntegerResidualData.k0Factor.size = 67 ^ 2
  simp only [IntegerResidualData.k0Factor, Array.size_append, K0Queries.k0Factor_rows000_size,
    K0Queries.k0Factor_rows032_size, K0Queries.k0Factor_rows064_size]
  decide +kernel

theorem K0_residual_extent :
    IntegerResidualGenerated.K0.residualNumerators.size = IntegerResidualGenerated.K0.dimension ^ 2 := by
  change IntegerResidualData.k0Residual.size = 67 ^ 2
  simp only [IntegerResidualData.k0Residual, Array.size_append, K0Queries.k0Residual_rows000_size,
    K0Queries.k0Residual_rows032_size, K0Queries.k0Residual_rows064_size]
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates
