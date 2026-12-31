/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/MixedCode158/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code158 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/MixedCode158/Rows000To005.mixed_rows_code158
   digest: Exact mixed_rows_code158 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code158Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code158_index000 :
    MixedNaturalRow directData (158 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 158 0 466 (6,64) 1
  · change directData.mixedMaps[158]!.pairNumbers[0]! = 466
    rw [mixed_numbers_code158]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,64) 12 8 2 1 158
      masks006 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[158]!.signs[0]! = 1
    rw [mixed_signs_code158]
    decide
  · exact Or.inl rfl

theorem mixed_row_code158_index001 :
    MixedNaturalRow directData (158 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 158 1 1267 (18,61) 1
  · change directData.mixedMaps[158]!.pairNumbers[1]! = 1267
    rw [mixed_numbers_code158]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,61) 10 8 4 1 158
      masks018 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[158]!.signs[1]! = 1
    rw [mixed_signs_code158]
    decide
  · exact Or.inl rfl

theorem mixed_row_code158_index002 :
    MixedNaturalRow directData (158 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 158 2 1399 (20,59) 1
  · change directData.mixedMaps[158]!.pairNumbers[2]! = 1399
    rw [mixed_numbers_code158]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,59) 6 0 8 9 158
      masks020 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[158]!.signs[2]! = 1
    rw [mixed_signs_code158]
    decide
  · exact Or.inl rfl

theorem mixed_row_code158_index003 :
    MixedNaturalRow directData (158 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 158 3 3973 (59,20) 1
  · change directData.mixedMaps[158]!.pairNumbers[3]! = 3973
    rw [mixed_numbers_code158]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,20) 8 9 6 0 158
      masks059 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[158]!.signs[3]! = 1
    rw [mixed_signs_code158]
    decide
  · exact Or.inl rfl

theorem mixed_row_code158_index004 :
    MixedNaturalRow directData (158 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 158 4 4105 (61,18) 1
  · change directData.mixedMaps[158]!.pairNumbers[4]! = 4105
    rw [mixed_numbers_code158]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,18) 4 1 10 8 158
      masks061 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[158]!.signs[4]! = 1
    rw [mixed_signs_code158]
    decide
  · exact Or.inl rfl

theorem mixed_row_code158_index005 :
    MixedNaturalRow directData (158 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 158 5 4294 (64,6) 1
  · change directData.mixedMaps[158]!.pairNumbers[5]! = 4294
    rw [mixed_numbers_code158]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,6) 2 1 12 8 158
      masks064 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[158]!.signs[5]! = 1
    rw [mixed_signs_code158]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code158 :
    ∀ i : Fin ((mixedCoordinates directData).gram 158).dimension,
      MixedRowSound directData (158 : Fin 256) i := by
  apply mixed_rows_of_natural directData 158 6 mixed_dimension_code158
  intro j
  fin_cases j
  · exact mixed_row_code158_index000
  · exact mixed_row_code158_index001
  · exact mixed_row_code158_index002
  · exact mixed_row_code158_index003
  · exact mixed_row_code158_index004
  · exact mixed_row_code158_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
