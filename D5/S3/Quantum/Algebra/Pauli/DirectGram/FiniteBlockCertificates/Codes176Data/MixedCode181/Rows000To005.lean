/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/MixedCode181/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code181 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/MixedCode181/Rows000To005.mixed_rows_code181
   digest: Exact mixed_rows_code181 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code181Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code181_index000 :
    MixedNaturalRow directData (181 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 181 0 525 (7,56) 1
  · change directData.mixedMaps[181]!.pairNumbers[0]! = 525
    rw [mixed_numbers_code181]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,56) 4 8 1 3 181
      masks007 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[181]!.signs[0]! = 1
    rw [mixed_signs_code181]
    decide
  · exact Or.inl rfl

theorem mixed_row_code181_index001 :
    MixedNaturalRow directData (181 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 181 1 2262 (33,51) 1
  · change directData.mixedMaps[181]!.pairNumbers[1]! = 2262
    rw [mixed_numbers_code181]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,51) 0 10 5 1 181
      masks033 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[181]!.signs[1]! = 1
    rw [mixed_signs_code181]
    decide
  · exact Or.inl rfl

theorem mixed_row_code181_index002 :
    MixedNaturalRow directData (181 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 181 2 2328 (34,50) 1
  · change directData.mixedMaps[181]!.pairNumbers[2]! = 2328
    rw [mixed_numbers_code181]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,50) 4 2 1 9 181
      masks034 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[181]!.signs[2]! = 1
    rw [mixed_signs_code181]
    decide
  · exact Or.inl rfl

theorem mixed_row_code181_index003 :
    MixedNaturalRow directData (181 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 181 3 3384 (50,34) 1
  · change directData.mixedMaps[181]!.pairNumbers[3]! = 3384
    rw [mixed_numbers_code181]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,34) 1 9 4 2 181
      masks050 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[181]!.signs[3]! = 1
    rw [mixed_signs_code181]
    decide
  · exact Or.inl rfl

theorem mixed_row_code181_index004 :
    MixedNaturalRow directData (181 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 181 4 3450 (51,33) 1
  · change directData.mixedMaps[181]!.pairNumbers[4]! = 3450
    rw [mixed_numbers_code181]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,33) 5 1 0 10 181
      masks051 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[181]!.signs[4]! = 1
    rw [mixed_signs_code181]
    decide
  · exact Or.inl rfl

theorem mixed_row_code181_index005 :
    MixedNaturalRow directData (181 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 181 5 3759 (56,7) 1
  · change directData.mixedMaps[181]!.pairNumbers[5]! = 3759
    rw [mixed_numbers_code181]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,7) 1 3 4 8 181
      masks056 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[181]!.signs[5]! = 1
    rw [mixed_signs_code181]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code181 :
    ∀ i : Fin ((mixedCoordinates directData).gram 181).dimension,
      MixedRowSound directData (181 : Fin 256) i := by
  apply mixed_rows_of_natural directData 181 6 mixed_dimension_code181
  intro j
  fin_cases j
  · exact mixed_row_code181_index000
  · exact mixed_row_code181_index001
  · exact mixed_row_code181_index002
  · exact mixed_row_code181_index003
  · exact mixed_row_code181_index004
  · exact mixed_row_code181_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
