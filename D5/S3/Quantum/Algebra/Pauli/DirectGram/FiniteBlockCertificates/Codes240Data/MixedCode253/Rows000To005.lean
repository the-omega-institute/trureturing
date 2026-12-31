/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode253/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code253 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode253/Rows000To005.mixed_rows_code253
   digest: Exact mixed_rows_code253 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code253Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code253_index000 :
    MixedNaturalRow directData (253 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 253 0 726 (10,56) 1
  · change directData.mixedMaps[253]!.pairNumbers[0]! = 726
    rw [mixed_numbers_code253]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,56) 12 12 1 3 253
      masks010 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[253]!.signs[0]! = 1
    rw [mixed_signs_code253]
    decide
  · exact Or.inl rfl

theorem mixed_row_code253_index001 :
    MixedNaturalRow directData (253 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 253 1 2196 (32,52) 1
  · change directData.mixedMaps[253]!.pairNumbers[1]! = 2196
    rw [mixed_numbers_code253]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,52) 8 10 5 5 253
      masks032 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[253]!.signs[1]! = 1
    rw [mixed_signs_code253]
    decide
  · exact Or.inl rfl

theorem mixed_row_code253_index002 :
    MixedNaturalRow directData (253 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 253 2 2394 (35,49) 1
  · change directData.mixedMaps[253]!.pairNumbers[2]! = 2394
    rw [mixed_numbers_code253]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,49) 4 6 9 9 253
      masks035 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[253]!.signs[2]! = 1
    rw [mixed_signs_code253]
    decide
  · exact Or.inl rfl

theorem mixed_row_code253_index003 :
    MixedNaturalRow directData (253 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 253 3 3318 (49,35) 1
  · change directData.mixedMaps[253]!.pairNumbers[3]! = 3318
    rw [mixed_numbers_code253]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,35) 9 9 4 6 253
      masks049 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[253]!.signs[3]! = 1
    rw [mixed_signs_code253]
    decide
  · exact Or.inl rfl

theorem mixed_row_code253_index004 :
    MixedNaturalRow directData (253 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 253 4 3516 (52,32) 1
  · change directData.mixedMaps[253]!.pairNumbers[4]! = 3516
    rw [mixed_numbers_code253]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,32) 5 5 8 10 253
      masks052 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[253]!.signs[4]! = 1
    rw [mixed_signs_code253]
    decide
  · exact Or.inl rfl

theorem mixed_row_code253_index005 :
    MixedNaturalRow directData (253 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 253 5 3762 (56,10) 1
  · change directData.mixedMaps[253]!.pairNumbers[5]! = 3762
    rw [mixed_numbers_code253]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,10) 1 3 12 12 253
      masks056 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[253]!.signs[5]! = 1
    rw [mixed_signs_code253]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code253 :
    ∀ i : Fin ((mixedCoordinates directData).gram 253).dimension,
      MixedRowSound directData (253 : Fin 256) i := by
  apply mixed_rows_of_natural directData 253 6 mixed_dimension_code253
  intro j
  fin_cases j
  · exact mixed_row_code253_index000
  · exact mixed_row_code253_index001
  · exact mixed_row_code253_index002
  · exact mixed_row_code253_index003
  · exact mixed_row_code253_index004
  · exact mixed_row_code253_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
