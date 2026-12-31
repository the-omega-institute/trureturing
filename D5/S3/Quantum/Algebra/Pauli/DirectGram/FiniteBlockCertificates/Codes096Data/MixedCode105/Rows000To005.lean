/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/MixedCode105/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code105 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/MixedCode105/Rows000To005.mixed_rows_code105
   digest: Exact mixed_rows_code105 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code105Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code105_index000 :
    MixedNaturalRow directData (105 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 105 0 917 (13,46) 1
  · change directData.mixedMaps[105]!.pairNumbers[0]! = 917
    rw [mixed_numbers_code105]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,46) 8 4 1 2 105
      masks013 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[105]!.signs[0]! = 1
    rw [mixed_signs_code105]
    decide
  · exact Or.inl rfl

theorem mixed_row_code105_index001 :
    MixedNaturalRow directData (105 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 105 1 2120 (31,43) 1
  · change directData.mixedMaps[105]!.pairNumbers[1]! = 2120
    rw [mixed_numbers_code105]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,43) 8 2 1 4 105
      masks031 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[105]!.signs[1]! = 1
    rw [mixed_signs_code105]
    decide
  · exact Or.inl rfl

theorem mixed_row_code105_index002 :
    MixedNaturalRow directData (105 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 105 2 2450 (36,38) 1
  · change directData.mixedMaps[105]!.pairNumbers[2]! = 2450
    rw [mixed_numbers_code105]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,38) 0 6 9 0 105
      masks036 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[105]!.signs[2]! = 1
    rw [mixed_signs_code105]
    decide
  · exact Or.inl rfl

theorem mixed_row_code105_index003 :
    MixedNaturalRow directData (105 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 105 3 2582 (38,36) 1
  · change directData.mixedMaps[105]!.pairNumbers[3]! = 2582
    rw [mixed_numbers_code105]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,36) 9 0 0 6 105
      masks038 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[105]!.signs[3]! = 1
    rw [mixed_signs_code105]
    decide
  · exact Or.inl rfl

theorem mixed_row_code105_index004 :
    MixedNaturalRow directData (105 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 105 4 2912 (43,31) 1
  · change directData.mixedMaps[105]!.pairNumbers[4]! = 2912
    rw [mixed_numbers_code105]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,31) 1 4 8 2 105
      masks043 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[105]!.signs[4]! = 1
    rw [mixed_signs_code105]
    decide
  · exact Or.inl rfl

theorem mixed_row_code105_index005 :
    MixedNaturalRow directData (105 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 105 5 3095 (46,13) 1
  · change directData.mixedMaps[105]!.pairNumbers[5]! = 3095
    rw [mixed_numbers_code105]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,13) 1 2 8 4 105
      masks046 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[105]!.signs[5]! = 1
    rw [mixed_signs_code105]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code105 :
    ∀ i : Fin ((mixedCoordinates directData).gram 105).dimension,
      MixedRowSound directData (105 : Fin 256) i := by
  apply mixed_rows_of_natural directData 105 6 mixed_dimension_code105
  intro j
  fin_cases j
  · exact mixed_row_code105_index000
  · exact mixed_row_code105_index001
  · exact mixed_row_code105_index002
  · exact mixed_row_code105_index003
  · exact mixed_row_code105_index004
  · exact mixed_row_code105_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
