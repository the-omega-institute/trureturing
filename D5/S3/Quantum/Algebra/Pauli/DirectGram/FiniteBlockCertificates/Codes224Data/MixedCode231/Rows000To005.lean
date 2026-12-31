/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/MixedCode231/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code231 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/MixedCode231/Rows000To005.mixed_rows_code231
   digest: Exact mixed_rows_code231 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code231Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code231_index000 :
    MixedNaturalRow directData (231 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 231 0 782 (11,45) 1
  · change directData.mixedMaps[231]!.pairNumbers[0]! = 782
    rw [mixed_numbers_code231]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,45) 4 12 3 2 231
      masks011 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[231]!.signs[0]! = 1
    rw [mixed_signs_code231]
    decide
  · exact Or.inl rfl

theorem mixed_row_code231_index001 :
    MixedNaturalRow directData (231 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 231 1 1784 (26,42) 1
  · change directData.mixedMaps[231]!.pairNumbers[1]! = 1784
    rw [mixed_numbers_code231]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,42) 2 10 5 4 231
      masks026 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[231]!.signs[1]! = 1
    rw [mixed_signs_code231]
    decide
  · exact Or.inl rfl

theorem mixed_row_code231_index002 :
    MixedNaturalRow directData (231 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 231 2 1916 (28,40) 1
  · change directData.mixedMaps[231]!.pairNumbers[2]! = 1916
    rw [mixed_numbers_code231]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,40) 6 6 1 8 231
      masks028 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[231]!.signs[2]! = 1
    rw [mixed_signs_code231]
    decide
  · exact Or.inl rfl

theorem mixed_row_code231_index003 :
    MixedNaturalRow directData (231 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 231 3 2708 (40,28) 1
  · change directData.mixedMaps[231]!.pairNumbers[3]! = 2708
    rw [mixed_numbers_code231]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,28) 1 8 6 6 231
      masks040 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[231]!.signs[3]! = 1
    rw [mixed_signs_code231]
    decide
  · exact Or.inl rfl

theorem mixed_row_code231_index004 :
    MixedNaturalRow directData (231 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 231 4 2840 (42,26) 1
  · change directData.mixedMaps[231]!.pairNumbers[4]! = 2840
    rw [mixed_numbers_code231]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,26) 5 4 2 10 231
      masks042 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[231]!.signs[4]! = 1
    rw [mixed_signs_code231]
    decide
  · exact Or.inl rfl

theorem mixed_row_code231_index005 :
    MixedNaturalRow directData (231 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 231 5 3026 (45,11) 1
  · change directData.mixedMaps[231]!.pairNumbers[5]! = 3026
    rw [mixed_numbers_code231]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,11) 3 2 4 12 231
      masks045 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[231]!.signs[5]! = 1
    rw [mixed_signs_code231]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code231 :
    ∀ i : Fin ((mixedCoordinates directData).gram 231).dimension,
      MixedRowSound directData (231 : Fin 256) i := by
  apply mixed_rows_of_natural directData 231 6 mixed_dimension_code231
  intro j
  fin_cases j
  · exact mixed_row_code231_index000
  · exact mixed_row_code231_index001
  · exact mixed_row_code231_index002
  · exact mixed_row_code231_index003
  · exact mixed_row_code231_index004
  · exact mixed_row_code231_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
