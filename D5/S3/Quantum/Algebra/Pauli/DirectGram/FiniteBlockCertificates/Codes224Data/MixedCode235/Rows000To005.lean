/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/MixedCode235/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code235 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/MixedCode235/Rows000To005.mixed_rows_code235
   digest: Exact mixed_rows_code235 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code235Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code235_index000 :
    MixedNaturalRow directData (235 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 235 0 983 (14,45) 1
  · change directData.mixedMaps[235]!.pairNumbers[0]! = 983
    rw [mixed_numbers_code235]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,45) 8 12 3 2 235
      masks014 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[235]!.signs[0]! = 1
    rw [mixed_signs_code235]
    decide
  · exact Or.inl rfl

theorem mixed_row_code235_index001 :
    MixedNaturalRow directData (235 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 235 1 1718 (25,43) 1
  · change directData.mixedMaps[235]!.pairNumbers[1]! = 1718
    rw [mixed_numbers_code235]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,43) 10 10 1 4 235
      masks025 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[235]!.signs[1]! = 1
    rw [mixed_signs_code235]
    decide
  · exact Or.inl rfl

theorem mixed_row_code235_index002 :
    MixedNaturalRow directData (235 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 235 2 1982 (29,39) 1
  · change directData.mixedMaps[235]!.pairNumbers[2]! = 1982
    rw [mixed_numbers_code235]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,39) 2 6 9 8 235
      masks029 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[235]!.signs[2]! = 1
    rw [mixed_signs_code235]
    decide
  · exact Or.inl rfl

theorem mixed_row_code235_index003 :
    MixedNaturalRow directData (235 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 235 3 2642 (39,29) 1
  · change directData.mixedMaps[235]!.pairNumbers[3]! = 2642
    rw [mixed_numbers_code235]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,29) 9 8 2 6 235
      masks039 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[235]!.signs[3]! = 1
    rw [mixed_signs_code235]
    decide
  · exact Or.inl rfl

theorem mixed_row_code235_index004 :
    MixedNaturalRow directData (235 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 235 4 2906 (43,25) 1
  · change directData.mixedMaps[235]!.pairNumbers[4]! = 2906
    rw [mixed_numbers_code235]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,25) 1 4 10 10 235
      masks043 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[235]!.signs[4]! = 1
    rw [mixed_signs_code235]
    decide
  · exact Or.inl rfl

theorem mixed_row_code235_index005 :
    MixedNaturalRow directData (235 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 235 5 3029 (45,14) 1
  · change directData.mixedMaps[235]!.pairNumbers[5]! = 3029
    rw [mixed_numbers_code235]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,14) 3 2 8 12 235
      masks045 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[235]!.signs[5]! = 1
    rw [mixed_signs_code235]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code235 :
    ∀ i : Fin ((mixedCoordinates directData).gram 235).dimension,
      MixedRowSound directData (235 : Fin 256) i := by
  apply mixed_rows_of_natural directData 235 6 mixed_dimension_code235
  intro j
  fin_cases j
  · exact mixed_row_code235_index000
  · exact mixed_row_code235_index001
  · exact mixed_row_code235_index002
  · exact mixed_row_code235_index003
  · exact mixed_row_code235_index004
  · exact mixed_row_code235_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
