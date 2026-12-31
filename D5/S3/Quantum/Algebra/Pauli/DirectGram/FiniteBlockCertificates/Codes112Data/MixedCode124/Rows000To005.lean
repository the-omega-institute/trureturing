/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/MixedCode124/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code124 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/MixedCode124/Rows000To005.mixed_rows_code124
   digest: Exact mixed_rows_code124 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code124Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code124_index000 :
    MixedNaturalRow directData (124 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 124 0 669 (9,66) 1
  · change directData.mixedMaps[124]!.pairNumbers[0]! = 669
    rw [mixed_numbers_code124]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,66) 12 4 0 3 124
      masks009 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[124]!.signs[0]! = 1
    rw [mixed_signs_code124]
    decide
  · exact Or.inl rfl

theorem mixed_row_code124_index001 :
    MixedNaturalRow directData (124 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 124 1 2139 (31,62) 1
  · change directData.mixedMaps[124]!.pairNumbers[1]! = 2139
    rw [mixed_numbers_code124]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,62) 8 2 4 5 124
      masks031 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[124]!.signs[1]! = 1
    rw [mixed_signs_code124]
    decide
  · exact Or.inl rfl

theorem mixed_row_code124_index002 :
    MixedNaturalRow directData (124 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 124 2 2403 (35,58) 1
  · change directData.mixedMaps[124]!.pairNumbers[2]! = 2403
    rw [mixed_numbers_code124]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,58) 4 6 8 1 124
      masks035 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[124]!.signs[2]! = 1
    rw [mixed_signs_code124]
    decide
  · exact Or.inl rfl

theorem mixed_row_code124_index003 :
    MixedNaturalRow directData (124 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 124 3 3921 (58,35) 1
  · change directData.mixedMaps[124]!.pairNumbers[3]! = 3921
    rw [mixed_numbers_code124]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,35) 8 1 4 6 124
      masks058 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[124]!.signs[3]! = 1
    rw [mixed_signs_code124]
    decide
  · exact Or.inl rfl

theorem mixed_row_code124_index004 :
    MixedNaturalRow directData (124 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 124 4 4185 (62,31) 1
  · change directData.mixedMaps[124]!.pairNumbers[4]! = 4185
    rw [mixed_numbers_code124]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,31) 4 5 8 2 124
      masks062 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[124]!.signs[4]! = 1
    rw [mixed_signs_code124]
    decide
  · exact Or.inl rfl

theorem mixed_row_code124_index005 :
    MixedNaturalRow directData (124 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 124 5 4431 (66,9) 1
  · change directData.mixedMaps[124]!.pairNumbers[5]! = 4431
    rw [mixed_numbers_code124]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,9) 0 3 12 4 124
      masks066 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[124]!.signs[5]! = 1
    rw [mixed_signs_code124]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code124 :
    ∀ i : Fin ((mixedCoordinates directData).gram 124).dimension,
      MixedRowSound directData (124 : Fin 256) i := by
  apply mixed_rows_of_natural directData 124 6 mixed_dimension_code124
  intro j
  fin_cases j
  · exact mixed_row_code124_index000
  · exact mixed_row_code124_index001
  · exact mixed_row_code124_index002
  · exact mixed_row_code124_index003
  · exact mixed_row_code124_index004
  · exact mixed_row_code124_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
