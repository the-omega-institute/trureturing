/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/MixedCode143/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code143 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/MixedCode143/Rows000To005.mixed_rows_code143
   digest: Exact mixed_rows_code143 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code143Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code143_index000 :
    MixedNaturalRow directData (143 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 143 0 446 (6,44) 1
  · change directData.mixedMaps[143]!.pairNumbers[0]! = 446
    rw [mixed_numbers_code143]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,44) 12 8 3 0 143
      masks006 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[143]!.signs[0]! = 1
    rw [mixed_signs_code143]
    decide
  · exact Or.inl rfl

theorem mixed_row_code143_index001 :
    MixedNaturalRow directData (143 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 143 1 1247 (18,41) 1
  · change directData.mixedMaps[143]!.pairNumbers[1]! = 1247
    rw [mixed_numbers_code143]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,41) 10 8 5 0 143
      masks018 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[143]!.signs[1]! = 1
    rw [mixed_signs_code143]
    decide
  · exact Or.inl rfl

theorem mixed_row_code143_index002 :
    MixedNaturalRow directData (143 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 143 2 1379 (20,39) 1
  · change directData.mixedMaps[143]!.pairNumbers[2]! = 1379
    rw [mixed_numbers_code143]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,39) 6 0 9 8 143
      masks020 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[143]!.signs[2]! = 1
    rw [mixed_signs_code143]
    decide
  · exact Or.inl rfl

theorem mixed_row_code143_index003 :
    MixedNaturalRow directData (143 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 143 3 2633 (39,20) 1
  · change directData.mixedMaps[143]!.pairNumbers[3]! = 2633
    rw [mixed_numbers_code143]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,20) 9 8 6 0 143
      masks039 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[143]!.signs[3]! = 1
    rw [mixed_signs_code143]
    decide
  · exact Or.inl rfl

theorem mixed_row_code143_index004 :
    MixedNaturalRow directData (143 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 143 4 2765 (41,18) 1
  · change directData.mixedMaps[143]!.pairNumbers[4]! = 2765
    rw [mixed_numbers_code143]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,18) 5 0 10 8 143
      masks041 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[143]!.signs[4]! = 1
    rw [mixed_signs_code143]
    decide
  · exact Or.inl rfl

theorem mixed_row_code143_index005 :
    MixedNaturalRow directData (143 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 143 5 2954 (44,6) 1
  · change directData.mixedMaps[143]!.pairNumbers[5]! = 2954
    rw [mixed_numbers_code143]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,6) 3 0 12 8 143
      masks044 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[143]!.signs[5]! = 1
    rw [mixed_signs_code143]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code143 :
    ∀ i : Fin ((mixedCoordinates directData).gram 143).dimension,
      MixedRowSound directData (143 : Fin 256) i := by
  apply mixed_rows_of_natural directData 143 6 mixed_dimension_code143
  intro j
  fin_cases j
  · exact mixed_row_code143_index000
  · exact mixed_row_code143_index001
  · exact mixed_row_code143_index002
  · exact mixed_row_code143_index003
  · exact mixed_row_code143_index004
  · exact mixed_row_code143_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
