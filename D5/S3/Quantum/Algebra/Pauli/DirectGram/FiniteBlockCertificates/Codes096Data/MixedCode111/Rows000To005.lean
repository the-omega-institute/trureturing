/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/MixedCode111/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code111 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/MixedCode111/Rows000To005.mixed_rows_code111
   digest: Exact mixed_rows_code111 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code111Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code111_index000 :
    MixedNaturalRow directData (111 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 111 0 648 (9,45) 1
  · change directData.mixedMaps[111]!.pairNumbers[0]! = 648
    rw [mixed_numbers_code111]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,45) 12 4 3 2 111
      masks009 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[111]!.signs[0]! = 1
    rw [mixed_signs_code111]
    decide
  · exact Or.inl rfl

theorem mixed_row_code111_index001 :
    MixedNaturalRow directData (111 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 111 1 1650 (24,42) 1
  · change directData.mixedMaps[111]!.pairNumbers[1]! = 1650
    rw [mixed_numbers_code111]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,42) 10 2 5 4 111
      masks024 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[111]!.signs[1]! = 1
    rw [mixed_signs_code111]
    decide
  · exact Or.inl rfl

theorem mixed_row_code111_index002 :
    MixedNaturalRow directData (111 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 111 2 1914 (28,38) 1
  · change directData.mixedMaps[111]!.pairNumbers[2]! = 1914
    rw [mixed_numbers_code111]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,38) 6 6 9 0 111
      masks028 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[111]!.signs[2]! = 1
    rw [mixed_signs_code111]
    decide
  · exact Or.inl rfl

theorem mixed_row_code111_index003 :
    MixedNaturalRow directData (111 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 111 3 2574 (38,28) 1
  · change directData.mixedMaps[111]!.pairNumbers[3]! = 2574
    rw [mixed_numbers_code111]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,28) 9 0 6 6 111
      masks038 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[111]!.signs[3]! = 1
    rw [mixed_signs_code111]
    decide
  · exact Or.inl rfl

theorem mixed_row_code111_index004 :
    MixedNaturalRow directData (111 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 111 4 2838 (42,24) 1
  · change directData.mixedMaps[111]!.pairNumbers[4]! = 2838
    rw [mixed_numbers_code111]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,24) 5 4 10 2 111
      masks042 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[111]!.signs[4]! = 1
    rw [mixed_signs_code111]
    decide
  · exact Or.inl rfl

theorem mixed_row_code111_index005 :
    MixedNaturalRow directData (111 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 111 5 3024 (45,9) 1
  · change directData.mixedMaps[111]!.pairNumbers[5]! = 3024
    rw [mixed_numbers_code111]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,9) 3 2 12 4 111
      masks045 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[111]!.signs[5]! = 1
    rw [mixed_signs_code111]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code111 :
    ∀ i : Fin ((mixedCoordinates directData).gram 111).dimension,
      MixedRowSound directData (111 : Fin 256) i := by
  apply mixed_rows_of_natural directData 111 6 mixed_dimension_code111
  intro j
  fin_cases j
  · exact mixed_row_code111_index000
  · exact mixed_row_code111_index001
  · exact mixed_row_code111_index002
  · exact mixed_row_code111_index003
  · exact mixed_row_code111_index004
  · exact mixed_row_code111_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
