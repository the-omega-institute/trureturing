/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/ArraySizes
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite k0Gram_rows000_size consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/ArraySizes.k0Gram_rows000_size
   digest: Exact k0Gram_rows000_size prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.QueryBase

/-! K0 actual-query pilot. All new K0 proof obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem k0Gram_rows000_size :
    IntegerResidualData.k0GramRows000.size = 2144 := by
  unfold IntegerResidualData.k0GramRows000
  simp only [Array.size_append]
  decide +kernel

theorem k0Gram_rows032_size :
    IntegerResidualData.k0GramRows032.size = 2144 := by
  unfold IntegerResidualData.k0GramRows032
  simp only [Array.size_append]
  decide +kernel

theorem k0Gram_rows064_size :
    IntegerResidualData.k0GramRows064.size = 201 := by
  change IntegerResidualData.k0GramRows064.toList.length = 201
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem k0Factor_rows000_size :
    IntegerResidualData.k0FactorRows000.size = 2144 := by
  change IntegerResidualData.k0FactorRows000.toList.length = 2144
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem k0Factor_rows032_size :
    IntegerResidualData.k0FactorRows032.size = 2144 := by
  unfold IntegerResidualData.k0FactorRows032
  simp only [Array.size_append]
  decide +kernel

theorem k0Factor_rows064_size :
    IntegerResidualData.k0FactorRows064.size = 201 := by
  change IntegerResidualData.k0FactorRows064.toList.length = 201
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem k0Residual_rows000_size :
    IntegerResidualData.k0ResidualRows000.size = 2144 := by
  unfold IntegerResidualData.k0ResidualRows000
  simp only [Array.size_append]
  decide +kernel

theorem k0Residual_rows032_size :
    IntegerResidualData.k0ResidualRows032.size = 2144 := by
  unfold IntegerResidualData.k0ResidualRows032
  simp only [Array.size_append]
  decide +kernel

theorem k0Residual_rows064_size :
    IntegerResidualData.k0ResidualRows064.size = 201 := by
  change IntegerResidualData.k0ResidualRows064.toList.length = 201
  rw [List.length_eq_lengthTR]
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
