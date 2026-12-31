/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/MixedCode062/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code062 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/MixedCode062/Rows000To005.mixed_rows_code062
   digest: Exact mixed_rows_code062 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code062Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code062_index000 :
    MixedNaturalRow directData (62 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 62 0 400 (5,65) 1
  · change directData.mixedMaps[62]!.pairNumbers[0]! = 400
    rw [mixed_numbers_code062]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,65) 12 0 2 3 62
      masks005 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[62]!.signs[0]! = 1
    rw [mixed_signs_code062]
    decide
  · exact Or.inl rfl

theorem mixed_row_code062_index001 :
    MixedNaturalRow directData (62 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 62 1 1669 (24,61) 1
  · change directData.mixedMaps[62]!.pairNumbers[1]! = 1669
    rw [mixed_numbers_code062]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,61) 10 2 4 1 62
      masks024 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[62]!.signs[1]! = 1
    rw [mixed_signs_code062]
    decide
  · exact Or.inl rfl

theorem mixed_row_code062_index002 :
    MixedNaturalRow directData (62 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 62 2 1867 (27,58) 1
  · change directData.mixedMaps[62]!.pairNumbers[2]! = 1867
    rw [mixed_numbers_code062]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,58) 6 2 8 1 62
      masks027 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[62]!.signs[2]! = 1
    rw [mixed_signs_code062]
    decide
  · exact Or.inl rfl

theorem mixed_row_code062_index003 :
    MixedNaturalRow directData (62 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 62 3 3913 (58,27) 1
  · change directData.mixedMaps[62]!.pairNumbers[3]! = 3913
    rw [mixed_numbers_code062]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,27) 8 1 6 2 62
      masks058 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[62]!.signs[3]! = 1
    rw [mixed_signs_code062]
    decide
  · exact Or.inl rfl

theorem mixed_row_code062_index004 :
    MixedNaturalRow directData (62 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 62 4 4111 (61,24) 1
  · change directData.mixedMaps[62]!.pairNumbers[4]! = 4111
    rw [mixed_numbers_code062]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,24) 4 1 10 2 62
      masks061 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[62]!.signs[4]! = 1
    rw [mixed_signs_code062]
    decide
  · exact Or.inl rfl

theorem mixed_row_code062_index005 :
    MixedNaturalRow directData (62 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 62 5 4360 (65,5) 1
  · change directData.mixedMaps[62]!.pairNumbers[5]! = 4360
    rw [mixed_numbers_code062]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,5) 2 3 12 0 62
      masks065 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[62]!.signs[5]! = 1
    rw [mixed_signs_code062]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code062 :
    ∀ i : Fin ((mixedCoordinates directData).gram 62).dimension,
      MixedRowSound directData (62 : Fin 256) i := by
  apply mixed_rows_of_natural directData 62 6 mixed_dimension_code062
  intro j
  fin_cases j
  · exact mixed_row_code062_index000
  · exact mixed_row_code062_index001
  · exact mixed_row_code062_index002
  · exact mixed_row_code062_index003
  · exact mixed_row_code062_index004
  · exact mixed_row_code062_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
