/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode188/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code188 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode188/Rows000To002.holo_rows_code188
   digest: Exact holo_rows_code188 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code188Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code188_index000 :
    HoloNaturalRow directData (188 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 188 0 447 (sortPair 6 66) 1
  · change directData.holoMaps[188]!.pairNumbers[0]! = 447
    rw [holo_numbers_code188]
    decide
  · exact row_decode_of_list_query directData 447 (sortPair 6 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 66) 12 8 0 3 188
      masks006 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[188]!.signs[0]! = 1
    rw [holo_signs_code188]
    decide
  · exact Or.inl rfl

theorem holo_row_code188_index001 :
    HoloNaturalRow directData (188 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 188 1 1677 (sortPair 32 61) 1
  · change directData.holoMaps[188]!.pairNumbers[1]! = 1677
    rw [holo_numbers_code188]
    decide
  · exact row_decode_of_list_query directData 1677 (sortPair 32 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 61) 8 10 4 1 188
      masks032 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[188]!.signs[1]! = 1
    rw [holo_signs_code188]
    decide
  · exact Or.inl rfl

theorem holo_row_code188_index002 :
    HoloNaturalRow directData (188 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 188 2 1742 (sortPair 34 59) 1
  · change directData.holoMaps[188]!.pairNumbers[2]! = 1742
    rw [holo_numbers_code188]
    decide
  · exact row_decode_of_list_query directData 1742 (sortPair 34 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 59) 4 2 8 9 188
      masks034 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[188]!.signs[2]! = 1
    rw [holo_signs_code188]
    decide
  · exact Or.inl rfl

theorem holo_rows_code188 :
    ∀ i : Fin ((holoCoordinates directData).gram 188).dimension,
      HoloRowSound directData (188 : Fin 256) i := by
  apply holo_rows_of_natural directData 188 3 holo_dimension_code188
  intro j
  fin_cases j
  · exact holo_row_code188_index000
  · exact holo_row_code188_index001
  · exact holo_row_code188_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
