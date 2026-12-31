/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/MixedCode120/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code120 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/MixedCode120/Rows000To005.mixed_rows_code120
   digest: Exact mixed_rows_code120 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code120Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code120_index000 :
    MixedNaturalRow directData (120 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 120 0 937 (13,66) 1
  · change directData.mixedMaps[120]!.pairNumbers[0]! = 937
    rw [mixed_numbers_code120]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,66) 8 4 0 3 120
      masks013 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[120]!.signs[0]! = 1
    rw [mixed_signs_code120]
    decide
  · exact Or.inl rfl

theorem mixed_row_code120_index001 :
    MixedNaturalRow directData (120 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 120 1 2140 (31,63) 1
  · change directData.mixedMaps[120]!.pairNumbers[1]! = 2140
    rw [mixed_numbers_code120]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,63) 8 2 0 5 120
      masks031 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[120]!.signs[1]! = 1
    rw [mixed_signs_code120]
    decide
  · exact Or.inl rfl

theorem mixed_row_code120_index002 :
    MixedNaturalRow directData (120 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 120 2 2470 (36,58) 1
  · change directData.mixedMaps[120]!.pairNumbers[2]! = 2470
    rw [mixed_numbers_code120]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,58) 0 6 8 1 120
      masks036 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[120]!.signs[2]! = 1
    rw [mixed_signs_code120]
    decide
  · exact Or.inl rfl

theorem mixed_row_code120_index003 :
    MixedNaturalRow directData (120 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 120 3 3922 (58,36) 1
  · change directData.mixedMaps[120]!.pairNumbers[3]! = 3922
    rw [mixed_numbers_code120]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,36) 8 1 0 6 120
      masks058 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[120]!.signs[3]! = 1
    rw [mixed_signs_code120]
    decide
  · exact Or.inl rfl

theorem mixed_row_code120_index004 :
    MixedNaturalRow directData (120 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 120 4 4252 (63,31) 1
  · change directData.mixedMaps[120]!.pairNumbers[4]! = 4252
    rw [mixed_numbers_code120]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,31) 0 5 8 2 120
      masks063 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[120]!.signs[4]! = 1
    rw [mixed_signs_code120]
    decide
  · exact Or.inl rfl

theorem mixed_row_code120_index005 :
    MixedNaturalRow directData (120 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 120 5 4435 (66,13) 1
  · change directData.mixedMaps[120]!.pairNumbers[5]! = 4435
    rw [mixed_numbers_code120]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,13) 0 3 8 4 120
      masks066 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[120]!.signs[5]! = 1
    rw [mixed_signs_code120]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code120 :
    ∀ i : Fin ((mixedCoordinates directData).gram 120).dimension,
      MixedRowSound directData (120 : Fin 256) i := by
  apply mixed_rows_of_natural directData 120 6 mixed_dimension_code120
  intro j
  fin_cases j
  · exact mixed_row_code120_index000
  · exact mixed_row_code120_index001
  · exact mixed_row_code120_index002
  · exact mixed_row_code120_index003
  · exact mixed_row_code120_index004
  · exact mixed_row_code120_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
