/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/ArraySizes
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite h0Gram_rows000_size consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/ArraySizes.h0Gram_rows000_size
   digest: Exact h0Gram_rows000_size prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.QueryBase

/-! H0 source-only pilot using unchanged actual Gram, factor and residual arrays. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

private theorem array_size_append_of_sizes {α : Type*}
    (xs ys : Array α) (m n : Nat) (hx : xs.size = m) (hy : ys.size = n) :
    (xs ++ ys).size = m + n := by
  rw [Array.size_append,hx,hy]

theorem h0Gram_rows000_size :
    IntegerResidualData.h0GramRows000.size = 2144 := by
  unfold IntegerResidualData.h0GramRows000
  apply array_size_append_of_sizes _ _ 1088 1056
  · apply array_size_append_of_sizes _ _ 512 576
    · apply array_size_append_of_sizes _ _ 256 256
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
    · apply array_size_append_of_sizes _ _ 256 320
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 192
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 128
          · decide +kernel
          · apply array_size_append_of_sizes _ _ 64 64
            · decide +kernel
            · decide +kernel
  · apply array_size_append_of_sizes _ _ 512 544
    · apply array_size_append_of_sizes _ _ 256 256
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
    · apply array_size_append_of_sizes _ _ 256 288
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 160
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 96
          · decide +kernel
          · apply array_size_append_of_sizes _ _ 64 32
            · decide +kernel
            · decide +kernel

theorem h0Gram_rows032_size :
    IntegerResidualData.h0GramRows032.size = 2144 := by
  unfold IntegerResidualData.h0GramRows032
  apply array_size_append_of_sizes _ _ 1088 1056
  · apply array_size_append_of_sizes _ _ 512 576
    · apply array_size_append_of_sizes _ _ 256 256
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
    · apply array_size_append_of_sizes _ _ 256 320
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 192
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 128
          · decide +kernel
          · apply array_size_append_of_sizes _ _ 64 64
            · decide +kernel
            · decide +kernel
  · apply array_size_append_of_sizes _ _ 512 544
    · apply array_size_append_of_sizes _ _ 256 256
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
    · apply array_size_append_of_sizes _ _ 256 288
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 160
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 96
          · decide +kernel
          · apply array_size_append_of_sizes _ _ 64 32
            · decide +kernel
            · decide +kernel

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
  unfold IntegerResidualData.h0FactorRows032
  apply array_size_append_of_sizes _ _ 1088 1056
  · apply array_size_append_of_sizes _ _ 512 576
    · apply array_size_append_of_sizes _ _ 256 256
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
    · apply array_size_append_of_sizes _ _ 256 320
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 192
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 128
          · decide +kernel
          · apply array_size_append_of_sizes _ _ 64 64
            · decide +kernel
            · decide +kernel
  · apply array_size_append_of_sizes _ _ 512 544
    · apply array_size_append_of_sizes _ _ 256 256
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
    · apply array_size_append_of_sizes _ _ 256 288
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 160
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 96
          · decide +kernel
          · apply array_size_append_of_sizes _ _ 64 32
            · decide +kernel
            · decide +kernel

theorem h0Factor_rows064_size :
    IntegerResidualData.h0FactorRows064.size = 201 := by
  change IntegerResidualData.h0FactorRows064.toList.length = 201
  rw [List.length_eq_lengthTR]
  decide +kernel

theorem h0Residual_rows000_size :
    IntegerResidualData.h0ResidualRows000.size = 2144 := by
  unfold IntegerResidualData.h0ResidualRows000
  apply array_size_append_of_sizes _ _ 1088 1056
  · apply array_size_append_of_sizes _ _ 512 576
    · apply array_size_append_of_sizes _ _ 256 256
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
    · apply array_size_append_of_sizes _ _ 256 320
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 192
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 128
          · decide +kernel
          · apply array_size_append_of_sizes _ _ 64 64
            · decide +kernel
            · decide +kernel
  · apply array_size_append_of_sizes _ _ 512 544
    · apply array_size_append_of_sizes _ _ 256 256
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
    · apply array_size_append_of_sizes _ _ 256 288
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 160
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 96
          · decide +kernel
          · apply array_size_append_of_sizes _ _ 64 32
            · decide +kernel
            · decide +kernel

theorem h0Residual_rows032_size :
    IntegerResidualData.h0ResidualRows032.size = 2144 := by
  unfold IntegerResidualData.h0ResidualRows032
  apply array_size_append_of_sizes _ _ 1088 1056
  · apply array_size_append_of_sizes _ _ 512 576
    · apply array_size_append_of_sizes _ _ 256 256
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
    · apply array_size_append_of_sizes _ _ 256 320
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 192
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 128
          · decide +kernel
          · apply array_size_append_of_sizes _ _ 64 64
            · decide +kernel
            · decide +kernel
  · apply array_size_append_of_sizes _ _ 512 544
    · apply array_size_append_of_sizes _ _ 256 256
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
    · apply array_size_append_of_sizes _ _ 256 288
      · apply array_size_append_of_sizes _ _ 128 128
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
      · apply array_size_append_of_sizes _ _ 128 160
        · apply array_size_append_of_sizes _ _ 64 64
          · decide +kernel
          · decide +kernel
        · apply array_size_append_of_sizes _ _ 64 96
          · decide +kernel
          · apply array_size_append_of_sizes _ _ 64 32
            · decide +kernel
            · decide +kernel

theorem h0Residual_rows064_size :
    IntegerResidualData.h0ResidualRows064.size = 201 := by
  change IntegerResidualData.h0ResidualRows064.toList.length = 201
  rw [List.length_eq_lengthTR]
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
