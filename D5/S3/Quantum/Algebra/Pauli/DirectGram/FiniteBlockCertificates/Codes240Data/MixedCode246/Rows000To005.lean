/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode246/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code246 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/MixedCode246/Rows000To005.mixed_rows_code246
   digest: Exact mixed_rows_code246 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code246Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code246_index000 :
    MixedNaturalRow directData (246 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 246 0 802 (11,65) 1
  · change directData.mixedMaps[246]!.pairNumbers[0]! = 802
    rw [mixed_numbers_code246]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,65) 4 12 2 3 246
      masks011 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[246]!.signs[0]! = 1
    rw [mixed_signs_code246]
    decide
  · exact Or.inl rfl

theorem mixed_row_code246_index001 :
    MixedNaturalRow directData (246 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 246 1 1804 (26,62) 1
  · change directData.mixedMaps[246]!.pairNumbers[1]! = 1804
    rw [mixed_numbers_code246]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,62) 2 10 4 5 246
      masks026 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[246]!.signs[1]! = 1
    rw [mixed_signs_code246]
    decide
  · exact Or.inl rfl

theorem mixed_row_code246_index002 :
    MixedNaturalRow directData (246 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 246 2 1936 (28,60) 1
  · change directData.mixedMaps[246]!.pairNumbers[2]! = 1936
    rw [mixed_numbers_code246]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,60) 6 6 0 9 246
      masks028 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[246]!.signs[2]! = 1
    rw [mixed_signs_code246]
    decide
  · exact Or.inl rfl

theorem mixed_row_code246_index003 :
    MixedNaturalRow directData (246 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 246 3 4048 (60,28) 1
  · change directData.mixedMaps[246]!.pairNumbers[3]! = 4048
    rw [mixed_numbers_code246]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,28) 0 9 6 6 246
      masks060 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[246]!.signs[3]! = 1
    rw [mixed_signs_code246]
    decide
  · exact Or.inl rfl

theorem mixed_row_code246_index004 :
    MixedNaturalRow directData (246 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 246 4 4180 (62,26) 1
  · change directData.mixedMaps[246]!.pairNumbers[4]! = 4180
    rw [mixed_numbers_code246]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,26) 4 5 2 10 246
      masks062 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[246]!.signs[4]! = 1
    rw [mixed_signs_code246]
    decide
  · exact Or.inl rfl

theorem mixed_row_code246_index005 :
    MixedNaturalRow directData (246 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 246 5 4366 (65,11) 1
  · change directData.mixedMaps[246]!.pairNumbers[5]! = 4366
    rw [mixed_numbers_code246]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,11) 2 3 4 12 246
      masks065 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[246]!.signs[5]! = 1
    rw [mixed_signs_code246]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code246 :
    ∀ i : Fin ((mixedCoordinates directData).gram 246).dimension,
      MixedRowSound directData (246 : Fin 256) i := by
  apply mixed_rows_of_natural directData 246 6 mixed_dimension_code246
  intro j
  fin_cases j
  · exact mixed_row_code246_index000
  · exact mixed_row_code246_index001
  · exact mixed_row_code246_index002
  · exact mixed_row_code246_index003
  · exact mixed_row_code246_index004
  · exact mixed_row_code246_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
