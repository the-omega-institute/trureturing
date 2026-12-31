/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode190/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code190 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode190/Rows000To002.holo_rows_code190
   digest: Exact holo_rows_code190 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code190Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code190_index000 :
    HoloNaturalRow directData (190 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 190 0 446 (sortPair 6 65) 1
  · change directData.holoMaps[190]!.pairNumbers[0]! = 446
    rw [holo_numbers_code190]
    decide
  · exact row_decode_of_list_query directData 446 (sortPair 6 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 65) 12 8 2 3 190
      masks006 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[190]!.signs[0]! = 1
    rw [holo_signs_code190]
    decide
  · exact Or.inl rfl

theorem holo_row_code190_index001 :
    HoloNaturalRow directData (190 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 190 1 1411 (sortPair 25 61) 1
  · change directData.holoMaps[190]!.pairNumbers[1]! = 1411
    rw [holo_numbers_code190]
    decide
  · exact row_decode_of_list_query directData 1411 (sortPair 25 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 61) 10 10 4 1 190
      masks025 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[190]!.signs[1]! = 1
    rw [holo_signs_code190]
    decide
  · exact Or.inl rfl

theorem holo_row_code190_index002 :
    HoloNaturalRow directData (190 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 190 2 1490 (sortPair 27 59) 1
  · change directData.holoMaps[190]!.pairNumbers[2]! = 1490
    rw [holo_numbers_code190]
    decide
  · exact row_decode_of_list_query directData 1490 (sortPair 27 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 59) 6 2 8 9 190
      masks027 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[190]!.signs[2]! = 1
    rw [holo_signs_code190]
    decide
  · exact Or.inl rfl

theorem holo_rows_code190 :
    ∀ i : Fin ((holoCoordinates directData).gram 190).dimension,
      HoloRowSound directData (190 : Fin 256) i := by
  apply holo_rows_of_natural directData 190 3 holo_dimension_code190
  intro j
  fin_cases j
  · exact holo_row_code190_index000
  · exact holo_row_code190_index001
  · exact holo_row_code190_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
