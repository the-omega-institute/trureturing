/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode248/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code248 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode248/Rows000To005.mixed_rows_code248
   digest: Exact mixed_rows_code248 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code248Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code248_index000 :
    MixedNaturalRow directData (248 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 248 0 1004 (14,66) 1
  · change directData.mixedMaps[248]!.pairNumbers[0]! = 1004
    rw [mixed_numbers_code248]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,66) 8 12 0 3 248
      masks014 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[248]!.signs[0]! = 1
    rw [mixed_signs_code248]
    decide
  · exact Or.inl rfl

theorem mixed_row_code248_index001 :
    MixedNaturalRow directData (248 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 248 1 2207 (32,63) 1
  · change directData.mixedMaps[248]!.pairNumbers[1]! = 2207
    rw [mixed_numbers_code248]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,63) 8 10 0 5 248
      masks032 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[248]!.signs[1]! = 1
    rw [mixed_signs_code248]
    decide
  · exact Or.inl rfl

theorem mixed_row_code248_index002 :
    MixedNaturalRow directData (248 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 248 2 2471 (36,59) 1
  · change directData.mixedMaps[248]!.pairNumbers[2]! = 2471
    rw [mixed_numbers_code248]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,59) 0 6 8 9 248
      masks036 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[248]!.signs[2]! = 1
    rw [mixed_signs_code248]
    decide
  · exact Or.inl rfl

theorem mixed_row_code248_index003 :
    MixedNaturalRow directData (248 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 248 3 3989 (59,36) 1
  · change directData.mixedMaps[248]!.pairNumbers[3]! = 3989
    rw [mixed_numbers_code248]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,36) 8 9 0 6 248
      masks059 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[248]!.signs[3]! = 1
    rw [mixed_signs_code248]
    decide
  · exact Or.inl rfl

theorem mixed_row_code248_index004 :
    MixedNaturalRow directData (248 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 248 4 4253 (63,32) 1
  · change directData.mixedMaps[248]!.pairNumbers[4]! = 4253
    rw [mixed_numbers_code248]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,32) 0 5 8 10 248
      masks063 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[248]!.signs[4]! = 1
    rw [mixed_signs_code248]
    decide
  · exact Or.inl rfl

theorem mixed_row_code248_index005 :
    MixedNaturalRow directData (248 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 248 5 4436 (66,14) 1
  · change directData.mixedMaps[248]!.pairNumbers[5]! = 4436
    rw [mixed_numbers_code248]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,14) 0 3 8 12 248
      masks066 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[248]!.signs[5]! = 1
    rw [mixed_signs_code248]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code248 :
    ∀ i : Fin ((mixedCoordinates directData).gram 248).dimension,
      MixedRowSound directData (248 : Fin 256) i := by
  apply mixed_rows_of_natural directData 248 6 mixed_dimension_code248
  intro j
  fin_cases j
  · exact mixed_row_code248_index000
  · exact mixed_row_code248_index001
  · exact mixed_row_code248_index002
  · exact mixed_row_code248_index003
  · exact mixed_row_code248_index004
  · exact mixed_row_code248_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
