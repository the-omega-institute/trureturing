/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/MixedCode218/Rows000To005
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed_rows_code218 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/MixedCode218/Rows000To005.mixed_rows_code218
   digest: Exact mixed_rows_code218 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code218Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code218_index000 :
    MixedNaturalRow directData (218 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 218 0 1002 (14,64) 1
  · change directData.mixedMaps[218]!.pairNumbers[0]! = 1002
    rw [mixed_numbers_code218]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,64) 8 12 2 1 218
      masks014 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[218]!.signs[0]! = 1
    rw [mixed_signs_code218]
    decide
  · exact Or.inl rfl

theorem mixed_row_code218_index001 :
    MixedNaturalRow directData (218 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 218 1 1269 (18,63) 1
  · change directData.mixedMaps[218]!.pairNumbers[1]! = 1269
    rw [mixed_numbers_code218]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,63) 10 8 0 5 218
      masks018 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[218]!.signs[1]! = 1
    rw [mixed_signs_code218]
    decide
  · exact Or.inl rfl

theorem mixed_row_code218_index002 :
    MixedNaturalRow directData (218 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 218 2 1533 (22,59) 1
  · change directData.mixedMaps[218]!.pairNumbers[2]! = 1533
    rw [mixed_numbers_code218]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,59) 2 4 8 9 218
      masks022 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[218]!.signs[2]! = 1
    rw [mixed_signs_code218]
    decide
  · exact Or.inl rfl

theorem mixed_row_code218_index003 :
    MixedNaturalRow directData (218 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 218 3 3975 (59,22) 1
  · change directData.mixedMaps[218]!.pairNumbers[3]! = 3975
    rw [mixed_numbers_code218]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,22) 8 9 2 4 218
      masks059 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[218]!.signs[3]! = 1
    rw [mixed_signs_code218]
    decide
  · exact Or.inl rfl

theorem mixed_row_code218_index004 :
    MixedNaturalRow directData (218 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 218 4 4239 (63,18) 1
  · change directData.mixedMaps[218]!.pairNumbers[4]! = 4239
    rw [mixed_numbers_code218]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,18) 0 5 10 8 218
      masks063 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[218]!.signs[4]! = 1
    rw [mixed_signs_code218]
    decide
  · exact Or.inl rfl

theorem mixed_row_code218_index005 :
    MixedNaturalRow directData (218 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 218 5 4302 (64,14) 1
  · change directData.mixedMaps[218]!.pairNumbers[5]! = 4302
    rw [mixed_numbers_code218]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,14) 2 1 8 12 218
      masks064 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[218]!.signs[5]! = 1
    rw [mixed_signs_code218]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code218 :
    ∀ i : Fin ((mixedCoordinates directData).gram 218).dimension,
      MixedRowSound directData (218 : Fin 256) i := by
  apply mixed_rows_of_natural directData 218 6 mixed_dimension_code218
  intro j
  fin_cases j
  · exact mixed_row_code218_index000
  · exact mixed_row_code218_index001
  · exact mixed_row_code218_index002
  · exact mixed_row_code218_index003
  · exact mixed_row_code218_index004
  · exact mixed_row_code218_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
