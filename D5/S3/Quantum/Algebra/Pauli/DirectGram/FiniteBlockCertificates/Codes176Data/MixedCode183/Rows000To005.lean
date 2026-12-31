/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/MixedCode183/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code183 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/MixedCode183/Rows000To005.mixed_rows_code183
   digest: Exact mixed_rows_code183 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code183Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code183_index000 :
    MixedNaturalRow directData (183 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 183 0 524 (7,55) 1
  · change directData.mixedMaps[183]!.pairNumbers[0]! = 524
    rw [mixed_numbers_code183]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,55) 4 8 3 3 183
      masks007 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[183]!.signs[0]! = 1
    rw [mixed_signs_code183]
    decide
  · exact Or.inl rfl

theorem mixed_row_code183_index001 :
    MixedNaturalRow directData (183 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 183 1 1793 (26,51) 1
  · change directData.mixedMaps[183]!.pairNumbers[1]! = 1793
    rw [mixed_numbers_code183]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,51) 2 10 5 1 183
      masks026 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[183]!.signs[1]! = 1
    rw [mixed_signs_code183]
    decide
  · exact Or.inl rfl

theorem mixed_row_code183_index002 :
    MixedNaturalRow directData (183 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 183 2 1859 (27,50) 1
  · change directData.mixedMaps[183]!.pairNumbers[2]! = 1859
    rw [mixed_numbers_code183]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,50) 6 2 1 9 183
      masks027 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[183]!.signs[2]! = 1
    rw [mixed_signs_code183]
    decide
  · exact Or.inl rfl

theorem mixed_row_code183_index003 :
    MixedNaturalRow directData (183 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 183 3 3377 (50,27) 1
  · change directData.mixedMaps[183]!.pairNumbers[3]! = 3377
    rw [mixed_numbers_code183]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,27) 1 9 6 2 183
      masks050 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[183]!.signs[3]! = 1
    rw [mixed_signs_code183]
    decide
  · exact Or.inl rfl

theorem mixed_row_code183_index004 :
    MixedNaturalRow directData (183 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 183 4 3443 (51,26) 1
  · change directData.mixedMaps[183]!.pairNumbers[4]! = 3443
    rw [mixed_numbers_code183]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,26) 5 1 2 10 183
      masks051 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[183]!.signs[4]! = 1
    rw [mixed_signs_code183]
    decide
  · exact Or.inl rfl

theorem mixed_row_code183_index005 :
    MixedNaturalRow directData (183 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 183 5 3692 (55,7) 1
  · change directData.mixedMaps[183]!.pairNumbers[5]! = 3692
    rw [mixed_numbers_code183]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,7) 3 3 4 8 183
      masks055 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[183]!.signs[5]! = 1
    rw [mixed_signs_code183]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code183 :
    ∀ i : Fin ((mixedCoordinates directData).gram 183).dimension,
      MixedRowSound directData (183 : Fin 256) i := by
  apply mixed_rows_of_natural directData 183 6 mixed_dimension_code183
  intro j
  fin_cases j
  · exact mixed_row_code183_index000
  · exact mixed_row_code183_index001
  · exact mixed_row_code183_index002
  · exact mixed_row_code183_index003
  · exact mixed_row_code183_index004
  · exact mixed_row_code183_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
