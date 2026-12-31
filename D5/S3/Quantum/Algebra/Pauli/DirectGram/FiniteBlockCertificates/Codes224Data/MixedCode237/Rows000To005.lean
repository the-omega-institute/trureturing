/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/MixedCode237/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code237 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/MixedCode237/Rows000To005.mixed_rows_code237
   digest: Exact mixed_rows_code237 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code237Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code237_index000 :
    MixedNaturalRow directData (237 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 237 0 716 (10,46) 1
  · change directData.mixedMaps[237]!.pairNumbers[0]! = 716
    rw [mixed_numbers_code237]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,46) 12 12 1 2 237
      masks010 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[237]!.signs[0]! = 1
    rw [mixed_signs_code237]
    decide
  · exact Or.inl rfl

theorem mixed_row_code237_index001 :
    MixedNaturalRow directData (237 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 237 1 2186 (32,42) 1
  · change directData.mixedMaps[237]!.pairNumbers[1]! = 2186
    rw [mixed_numbers_code237]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,42) 8 10 5 4 237
      masks032 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[237]!.signs[1]! = 1
    rw [mixed_signs_code237]
    decide
  · exact Or.inl rfl

theorem mixed_row_code237_index002 :
    MixedNaturalRow directData (237 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 237 2 2384 (35,39) 1
  · change directData.mixedMaps[237]!.pairNumbers[2]! = 2384
    rw [mixed_numbers_code237]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,39) 4 6 9 8 237
      masks035 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[237]!.signs[2]! = 1
    rw [mixed_signs_code237]
    decide
  · exact Or.inl rfl

theorem mixed_row_code237_index003 :
    MixedNaturalRow directData (237 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 237 3 2648 (39,35) 1
  · change directData.mixedMaps[237]!.pairNumbers[3]! = 2648
    rw [mixed_numbers_code237]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,35) 9 8 4 6 237
      masks039 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[237]!.signs[3]! = 1
    rw [mixed_signs_code237]
    decide
  · exact Or.inl rfl

theorem mixed_row_code237_index004 :
    MixedNaturalRow directData (237 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 237 4 2846 (42,32) 1
  · change directData.mixedMaps[237]!.pairNumbers[4]! = 2846
    rw [mixed_numbers_code237]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,32) 5 4 8 10 237
      masks042 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[237]!.signs[4]! = 1
    rw [mixed_signs_code237]
    decide
  · exact Or.inl rfl

theorem mixed_row_code237_index005 :
    MixedNaturalRow directData (237 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 237 5 3092 (46,10) 1
  · change directData.mixedMaps[237]!.pairNumbers[5]! = 3092
    rw [mixed_numbers_code237]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,10) 1 2 12 12 237
      masks046 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[237]!.signs[5]! = 1
    rw [mixed_signs_code237]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code237 :
    ∀ i : Fin ((mixedCoordinates directData).gram 237).dimension,
      MixedRowSound directData (237 : Fin 256) i := by
  apply mixed_rows_of_natural directData 237 6 mixed_dimension_code237
  intro j
  fin_cases j
  · exact mixed_row_code237_index000
  · exact mixed_row_code237_index001
  · exact mixed_row_code237_index002
  · exact mixed_row_code237_index003
  · exact mixed_row_code237_index004
  · exact mixed_row_code237_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
