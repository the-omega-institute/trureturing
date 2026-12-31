/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode245/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code245 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode245/Rows000To005.mixed_rows_code245
   digest: Exact mixed_rows_code245 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code245Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code245_index000 :
    MixedNaturalRow directData (245 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 245 0 793 (11,56) 1
  · change directData.mixedMaps[245]!.pairNumbers[0]! = 793
    rw [mixed_numbers_code245]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,56) 4 12 1 3 245
      masks011 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[245]!.signs[0]! = 1
    rw [mixed_signs_code245]
    decide
  · exact Or.inl rfl

theorem mixed_row_code245_index001 :
    MixedNaturalRow directData (245 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 245 1 2263 (33,52) 1
  · change directData.mixedMaps[245]!.pairNumbers[1]! = 2263
    rw [mixed_numbers_code245]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,52) 0 10 5 5 245
      masks033 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[245]!.signs[1]! = 1
    rw [mixed_signs_code245]
    decide
  · exact Or.inl rfl

theorem mixed_row_code245_index002 :
    MixedNaturalRow directData (245 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 245 2 2395 (35,50) 1
  · change directData.mixedMaps[245]!.pairNumbers[2]! = 2395
    rw [mixed_numbers_code245]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,50) 4 6 1 9 245
      masks035 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[245]!.signs[2]! = 1
    rw [mixed_signs_code245]
    decide
  · exact Or.inl rfl

theorem mixed_row_code245_index003 :
    MixedNaturalRow directData (245 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 245 3 3385 (50,35) 1
  · change directData.mixedMaps[245]!.pairNumbers[3]! = 3385
    rw [mixed_numbers_code245]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,35) 1 9 4 6 245
      masks050 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[245]!.signs[3]! = 1
    rw [mixed_signs_code245]
    decide
  · exact Or.inl rfl

theorem mixed_row_code245_index004 :
    MixedNaturalRow directData (245 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 245 4 3517 (52,33) 1
  · change directData.mixedMaps[245]!.pairNumbers[4]! = 3517
    rw [mixed_numbers_code245]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,33) 5 5 0 10 245
      masks052 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[245]!.signs[4]! = 1
    rw [mixed_signs_code245]
    decide
  · exact Or.inl rfl

theorem mixed_row_code245_index005 :
    MixedNaturalRow directData (245 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 245 5 3763 (56,11) 1
  · change directData.mixedMaps[245]!.pairNumbers[5]! = 3763
    rw [mixed_numbers_code245]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,11) 1 3 4 12 245
      masks056 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[245]!.signs[5]! = 1
    rw [mixed_signs_code245]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code245 :
    ∀ i : Fin ((mixedCoordinates directData).gram 245).dimension,
      MixedRowSound directData (245 : Fin 256) i := by
  apply mixed_rows_of_natural directData 245 6 mixed_dimension_code245
  intro j
  fin_cases j
  · exact mixed_row_code245_index000
  · exact mixed_row_code245_index001
  · exact mixed_row_code245_index002
  · exact mixed_row_code245_index003
  · exact mixed_row_code245_index004
  · exact mixed_row_code245_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
