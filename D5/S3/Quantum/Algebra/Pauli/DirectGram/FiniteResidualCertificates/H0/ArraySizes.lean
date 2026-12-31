import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.QueryBase

/-! H0 source-only pilot using unchanged actual Gram, factor and residual arrays. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

theorem h0Gram_rows000_size :
    IntegerResidualData.h0GramRows000.size = 2144 := by
  change IntegerResidualData.h0GramRows000.toList.length = 2144
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem h0Gram_rows032_size :
    IntegerResidualData.h0GramRows032.size = 2144 := by
  change IntegerResidualData.h0GramRows032.toList.length = 2144
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem h0Gram_rows064_size :
    IntegerResidualData.h0GramRows064.size = 201 := by
  change IntegerResidualData.h0GramRows064.toList.length = 201
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem h0Factor_rows000_size :
    IntegerResidualData.h0FactorRows000.size = 2144 := by
  change IntegerResidualData.h0FactorRows000.toList.length = 2144
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem h0Factor_rows032_size :
    IntegerResidualData.h0FactorRows032.size = 2144 := by
  change IntegerResidualData.h0FactorRows032.toList.length = 2144
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem h0Factor_rows064_size :
    IntegerResidualData.h0FactorRows064.size = 201 := by
  change IntegerResidualData.h0FactorRows064.toList.length = 201
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem h0Residual_rows000_size :
    IntegerResidualData.h0ResidualRows000.size = 2144 := by
  change IntegerResidualData.h0ResidualRows000.toList.length = 2144
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem h0Residual_rows032_size :
    IntegerResidualData.h0ResidualRows032.size = 2144 := by
  change IntegerResidualData.h0ResidualRows032.toList.length = 2144
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem h0Residual_rows064_size :
    IntegerResidualData.h0ResidualRows064.size = 201 := by
  change IntegerResidualData.h0ResidualRows064.toList.length = 201
  rw [List.length_eq_lengthTR]
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
