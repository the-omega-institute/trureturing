import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.GramCompatibility

/-! H0 source-only pilot using unchanged actual Gram, factor and residual arrays. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem H0_scale_valid :
    IntegerResidualGenerated.H0.ScaleValid := by
  decide +kernel

theorem H0_residual_compatible :
    DirectBlockAssembly.ResidualCompatible
      (Quartic.Generated.directData.holoGrams[0]!) IntegerResidualGenerated.H0 := by
  unfold DirectBlockAssembly.ResidualCompatible
  refine ⟨rfl, rfl, ?_⟩
  exact H0Queries.holo0_actual_gram_identity

theorem H0_gram_extent :
    IntegerResidualGenerated.H0.gramNumerators.size = IntegerResidualGenerated.H0.dimension ^ 2 := by
  change IntegerResidualData.h0Gram.size = 67 ^ 2
  simp only [IntegerResidualData.h0Gram, Array.size_append, H0Queries.h0Gram_rows000_size,
    H0Queries.h0Gram_rows032_size, H0Queries.h0Gram_rows064_size]
  decide +kernel

theorem H0_factor_extent :
    IntegerResidualGenerated.H0.factorNumerators.size = IntegerResidualGenerated.H0.dimension ^ 2 := by
  change IntegerResidualData.h0Factor.size = 67 ^ 2
  simp only [IntegerResidualData.h0Factor, Array.size_append, H0Queries.h0Factor_rows000_size,
    H0Queries.h0Factor_rows032_size, H0Queries.h0Factor_rows064_size]
  decide +kernel

theorem H0_residual_extent :
    IntegerResidualGenerated.H0.residualNumerators.size = IntegerResidualGenerated.H0.dimension ^ 2 := by
  change IntegerResidualData.h0Residual.size = 67 ^ 2
  simp only [IntegerResidualData.h0Residual, Array.size_append, H0Queries.h0Residual_rows000_size,
    H0Queries.h0Residual_rows032_size, H0Queries.h0Residual_rows064_size]
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates
