/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/MixedCode189/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code189 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/MixedCode189/Rows000To005.mixed_rows_code189
   digest: Exact mixed_rows_code189 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code189Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code189_index000 :
    MixedNaturalRow directData (189 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 189 0 458 (6,56) 1
  · change directData.mixedMaps[189]!.pairNumbers[0]! = 458
    rw [mixed_numbers_code189]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,56) 12 8 1 3 189
      masks006 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[189]!.signs[0]! = 1
    rw [mixed_signs_code189]
    decide
  · exact Or.inl rfl

theorem mixed_row_code189_index001 :
    MixedNaturalRow directData (189 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 189 1 2195 (32,51) 1
  · change directData.mixedMaps[189]!.pairNumbers[1]! = 2195
    rw [mixed_numbers_code189]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,51) 8 10 5 1 189
      masks032 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[189]!.signs[1]! = 1
    rw [mixed_signs_code189]
    decide
  · exact Or.inl rfl

theorem mixed_row_code189_index002 :
    MixedNaturalRow directData (189 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 189 2 2327 (34,49) 1
  · change directData.mixedMaps[189]!.pairNumbers[2]! = 2327
    rw [mixed_numbers_code189]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,49) 4 2 9 9 189
      masks034 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[189]!.signs[2]! = 1
    rw [mixed_signs_code189]
    decide
  · exact Or.inl rfl

theorem mixed_row_code189_index003 :
    MixedNaturalRow directData (189 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 189 3 3317 (49,34) 1
  · change directData.mixedMaps[189]!.pairNumbers[3]! = 3317
    rw [mixed_numbers_code189]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,34) 9 9 4 2 189
      masks049 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[189]!.signs[3]! = 1
    rw [mixed_signs_code189]
    decide
  · exact Or.inl rfl

theorem mixed_row_code189_index004 :
    MixedNaturalRow directData (189 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 189 4 3449 (51,32) 1
  · change directData.mixedMaps[189]!.pairNumbers[4]! = 3449
    rw [mixed_numbers_code189]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,32) 5 1 8 10 189
      masks051 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[189]!.signs[4]! = 1
    rw [mixed_signs_code189]
    decide
  · exact Or.inl rfl

theorem mixed_row_code189_index005 :
    MixedNaturalRow directData (189 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 189 5 3758 (56,6) 1
  · change directData.mixedMaps[189]!.pairNumbers[5]! = 3758
    rw [mixed_numbers_code189]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,6) 1 3 12 8 189
      masks056 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[189]!.signs[5]! = 1
    rw [mixed_signs_code189]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code189 :
    ∀ i : Fin ((mixedCoordinates directData).gram 189).dimension,
      MixedRowSound directData (189 : Fin 256) i := by
  apply mixed_rows_of_natural directData 189 6 mixed_dimension_code189
  intro j
  fin_cases j
  · exact mixed_row_code189_index000
  · exact mixed_row_code189_index001
  · exact mixed_row_code189_index002
  · exact mixed_row_code189_index003
  · exact mixed_row_code189_index004
  · exact mixed_row_code189_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
