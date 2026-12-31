/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/MixedCode214/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code214 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/MixedCode214/Rows000To005.mixed_rows_code214
   digest: Exact mixed_rows_code214 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code214Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code214_index000 :
    MixedNaturalRow directData (214 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 214 0 801 (11,64) 1
  · change directData.mixedMaps[214]!.pairNumbers[0]! = 801
    rw [mixed_numbers_code214]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,64) 4 12 2 1 214
      masks011 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[214]!.signs[0]! = 1
    rw [mixed_signs_code214]
    decide
  · exact Or.inl rfl

theorem mixed_row_code214_index001 :
    MixedNaturalRow directData (214 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 214 1 1335 (19,62) 1
  · change directData.mixedMaps[214]!.pairNumbers[1]! = 1335
    rw [mixed_numbers_code214]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,62) 2 8 4 5 214
      masks019 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[214]!.signs[1]! = 1
    rw [mixed_signs_code214]
    decide
  · exact Or.inl rfl

theorem mixed_row_code214_index002 :
    MixedNaturalRow directData (214 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 214 2 1467 (21,60) 1
  · change directData.mixedMaps[214]!.pairNumbers[2]! = 1467
    rw [mixed_numbers_code214]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,60) 6 4 0 9 214
      masks021 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[214]!.signs[2]! = 1
    rw [mixed_signs_code214]
    decide
  · exact Or.inl rfl

theorem mixed_row_code214_index003 :
    MixedNaturalRow directData (214 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 214 3 4041 (60,21) 1
  · change directData.mixedMaps[214]!.pairNumbers[3]! = 4041
    rw [mixed_numbers_code214]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,21) 0 9 6 4 214
      masks060 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[214]!.signs[3]! = 1
    rw [mixed_signs_code214]
    decide
  · exact Or.inl rfl

theorem mixed_row_code214_index004 :
    MixedNaturalRow directData (214 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 214 4 4173 (62,19) 1
  · change directData.mixedMaps[214]!.pairNumbers[4]! = 4173
    rw [mixed_numbers_code214]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,19) 4 5 2 8 214
      masks062 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[214]!.signs[4]! = 1
    rw [mixed_signs_code214]
    decide
  · exact Or.inl rfl

theorem mixed_row_code214_index005 :
    MixedNaturalRow directData (214 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 214 5 4299 (64,11) 1
  · change directData.mixedMaps[214]!.pairNumbers[5]! = 4299
    rw [mixed_numbers_code214]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,11) 2 1 4 12 214
      masks064 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[214]!.signs[5]! = 1
    rw [mixed_signs_code214]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code214 :
    ∀ i : Fin ((mixedCoordinates directData).gram 214).dimension,
      MixedRowSound directData (214 : Fin 256) i := by
  apply mixed_rows_of_natural directData 214 6 mixed_dimension_code214
  intro j
  fin_cases j
  · exact mixed_row_code214_index000
  · exact mixed_row_code214_index001
  · exact mixed_row_code214_index002
  · exact mixed_row_code214_index003
  · exact mixed_row_code214_index004
  · exact mixed_row_code214_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
