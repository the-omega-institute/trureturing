/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/MixedCode175/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code175 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/MixedCode175/Rows000To005.mixed_rows_code175
   digest: Exact mixed_rows_code175 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code175Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code175_index000 :
    MixedNaturalRow directData (175 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 175 0 447 (6,45) 1
  · change directData.mixedMaps[175]!.pairNumbers[0]! = 447
    rw [mixed_numbers_code175]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,45) 12 8 3 2 175
      masks006 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[175]!.signs[0]! = 1
    rw [mixed_signs_code175]
    decide
  · exact Or.inl rfl

theorem mixed_row_code175_index001 :
    MixedNaturalRow directData (175 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 175 1 1716 (25,41) 1
  · change directData.mixedMaps[175]!.pairNumbers[1]! = 1716
    rw [mixed_numbers_code175]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,41) 10 10 5 0 175
      masks025 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[175]!.signs[1]! = 1
    rw [mixed_signs_code175]
    decide
  · exact Or.inl rfl

theorem mixed_row_code175_index002 :
    MixedNaturalRow directData (175 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 175 2 1848 (27,39) 1
  · change directData.mixedMaps[175]!.pairNumbers[2]! = 1848
    rw [mixed_numbers_code175]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,39) 6 2 9 8 175
      masks027 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[175]!.signs[2]! = 1
    rw [mixed_signs_code175]
    decide
  · exact Or.inl rfl

theorem mixed_row_code175_index003 :
    MixedNaturalRow directData (175 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 175 3 2640 (39,27) 1
  · change directData.mixedMaps[175]!.pairNumbers[3]! = 2640
    rw [mixed_numbers_code175]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,27) 9 8 6 2 175
      masks039 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[175]!.signs[3]! = 1
    rw [mixed_signs_code175]
    decide
  · exact Or.inl rfl

theorem mixed_row_code175_index004 :
    MixedNaturalRow directData (175 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 175 4 2772 (41,25) 1
  · change directData.mixedMaps[175]!.pairNumbers[4]! = 2772
    rw [mixed_numbers_code175]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,25) 5 0 10 10 175
      masks041 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[175]!.signs[4]! = 1
    rw [mixed_signs_code175]
    decide
  · exact Or.inl rfl

theorem mixed_row_code175_index005 :
    MixedNaturalRow directData (175 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 175 5 3021 (45,6) 1
  · change directData.mixedMaps[175]!.pairNumbers[5]! = 3021
    rw [mixed_numbers_code175]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,6) 3 2 12 8 175
      masks045 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[175]!.signs[5]! = 1
    rw [mixed_signs_code175]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code175 :
    ∀ i : Fin ((mixedCoordinates directData).gram 175).dimension,
      MixedRowSound directData (175 : Fin 256) i := by
  apply mixed_rows_of_natural directData 175 6 mixed_dimension_code175
  intro j
  fin_cases j
  · exact mixed_row_code175_index000
  · exact mixed_row_code175_index001
  · exact mixed_row_code175_index002
  · exact mixed_row_code175_index003
  · exact mixed_row_code175_index004
  · exact mixed_row_code175_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
