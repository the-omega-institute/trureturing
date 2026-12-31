/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode249/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code249 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode249/Rows000To005.mixed_rows_code249
   digest: Exact mixed_rows_code249 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code249Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code249_index000 :
    MixedNaturalRow directData (249 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 249 0 994 (14,56) 1
  · change directData.mixedMaps[249]!.pairNumbers[0]! = 994
    rw [mixed_numbers_code249]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,56) 8 12 1 3 249
      masks014 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[249]!.signs[0]! = 1
    rw [mixed_signs_code249]
    decide
  · exact Or.inl rfl

theorem mixed_row_code249_index001 :
    MixedNaturalRow directData (249 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 249 1 2197 (32,53) 1
  · change directData.mixedMaps[249]!.pairNumbers[1]! = 2197
    rw [mixed_numbers_code249]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,53) 8 10 1 5 249
      masks032 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[249]!.signs[1]! = 1
    rw [mixed_signs_code249]
    decide
  · exact Or.inl rfl

theorem mixed_row_code249_index002 :
    MixedNaturalRow directData (249 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 249 2 2461 (36,49) 1
  · change directData.mixedMaps[249]!.pairNumbers[2]! = 2461
    rw [mixed_numbers_code249]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,49) 0 6 9 9 249
      masks036 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[249]!.signs[2]! = 1
    rw [mixed_signs_code249]
    decide
  · exact Or.inl rfl

theorem mixed_row_code249_index003 :
    MixedNaturalRow directData (249 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 249 3 3319 (49,36) 1
  · change directData.mixedMaps[249]!.pairNumbers[3]! = 3319
    rw [mixed_numbers_code249]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,36) 9 9 0 6 249
      masks049 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[249]!.signs[3]! = 1
    rw [mixed_signs_code249]
    decide
  · exact Or.inl rfl

theorem mixed_row_code249_index004 :
    MixedNaturalRow directData (249 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 249 4 3583 (53,32) 1
  · change directData.mixedMaps[249]!.pairNumbers[4]! = 3583
    rw [mixed_numbers_code249]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,32) 1 5 8 10 249
      masks053 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[249]!.signs[4]! = 1
    rw [mixed_signs_code249]
    decide
  · exact Or.inl rfl

theorem mixed_row_code249_index005 :
    MixedNaturalRow directData (249 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 249 5 3766 (56,14) 1
  · change directData.mixedMaps[249]!.pairNumbers[5]! = 3766
    rw [mixed_numbers_code249]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,14) 1 3 8 12 249
      masks056 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[249]!.signs[5]! = 1
    rw [mixed_signs_code249]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code249 :
    ∀ i : Fin ((mixedCoordinates directData).gram 249).dimension,
      MixedRowSound directData (249 : Fin 256) i := by
  apply mixed_rows_of_natural directData 249 6 mixed_dimension_code249
  intro j
  fin_cases j
  · exact mixed_row_code249_index000
  · exact mixed_row_code249_index001
  · exact mixed_row_code249_index002
  · exact mixed_row_code249_index003
  · exact mixed_row_code249_index004
  · exact mixed_row_code249_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
