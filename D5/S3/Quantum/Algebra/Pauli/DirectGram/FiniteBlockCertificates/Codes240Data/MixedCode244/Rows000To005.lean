/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode244/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code244 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode244/Rows000To005.mixed_rows_code244
   digest: Exact mixed_rows_code244 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code244Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code244_index000 :
    MixedNaturalRow directData (244 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 244 0 803 (11,66) 1
  · change directData.mixedMaps[244]!.pairNumbers[0]! = 803
    rw [mixed_numbers_code244]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,66) 4 12 0 3 244
      masks011 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[244]!.signs[0]! = 1
    rw [mixed_signs_code244]
    decide
  · exact Or.inl rfl

theorem mixed_row_code244_index001 :
    MixedNaturalRow directData (244 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 244 1 2273 (33,62) 1
  · change directData.mixedMaps[244]!.pairNumbers[1]! = 2273
    rw [mixed_numbers_code244]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,62) 0 10 4 5 244
      masks033 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[244]!.signs[1]! = 1
    rw [mixed_signs_code244]
    decide
  · exact Or.inl rfl

theorem mixed_row_code244_index002 :
    MixedNaturalRow directData (244 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 244 2 2405 (35,60) 1
  · change directData.mixedMaps[244]!.pairNumbers[2]! = 2405
    rw [mixed_numbers_code244]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,60) 4 6 0 9 244
      masks035 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[244]!.signs[2]! = 1
    rw [mixed_signs_code244]
    decide
  · exact Or.inl rfl

theorem mixed_row_code244_index003 :
    MixedNaturalRow directData (244 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 244 3 4055 (60,35) 1
  · change directData.mixedMaps[244]!.pairNumbers[3]! = 4055
    rw [mixed_numbers_code244]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,35) 0 9 4 6 244
      masks060 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[244]!.signs[3]! = 1
    rw [mixed_signs_code244]
    decide
  · exact Or.inl rfl

theorem mixed_row_code244_index004 :
    MixedNaturalRow directData (244 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 244 4 4187 (62,33) 1
  · change directData.mixedMaps[244]!.pairNumbers[4]! = 4187
    rw [mixed_numbers_code244]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,33) 4 5 0 10 244
      masks062 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[244]!.signs[4]! = 1
    rw [mixed_signs_code244]
    decide
  · exact Or.inl rfl

theorem mixed_row_code244_index005 :
    MixedNaturalRow directData (244 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 244 5 4433 (66,11) 1
  · change directData.mixedMaps[244]!.pairNumbers[5]! = 4433
    rw [mixed_numbers_code244]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,11) 0 3 4 12 244
      masks066 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[244]!.signs[5]! = 1
    rw [mixed_signs_code244]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code244 :
    ∀ i : Fin ((mixedCoordinates directData).gram 244).dimension,
      MixedRowSound directData (244 : Fin 256) i := by
  apply mixed_rows_of_natural directData 244 6 mixed_dimension_code244
  intro j
  fin_cases j
  · exact mixed_row_code244_index000
  · exact mixed_row_code244_index001
  · exact mixed_row_code244_index002
  · exact mixed_row_code244_index003
  · exact mixed_row_code244_index004
  · exact mixed_row_code244_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
