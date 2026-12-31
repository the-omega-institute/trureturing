/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode062/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code062 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode062/Rows000To002.holo_rows_code062
   digest: Exact holo_rows_code062 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code062Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code062_index000 :
    HoloNaturalRow directData (62 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 62 0 385 (sortPair 5 65) 1
  · change directData.holoMaps[62]!.pairNumbers[0]! = 385
    rw [holo_numbers_code062]
    decide
  · exact row_decode_of_list_query directData 385 (sortPair 5 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 65) 12 0 2 3 62
      masks005 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[62]!.signs[0]! = 1
    rw [holo_signs_code062]
    decide
  · exact Or.inl rfl

theorem holo_row_code062_index001 :
    HoloNaturalRow directData (62 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 62 1 1369 (sortPair 24 61) 1
  · change directData.holoMaps[62]!.pairNumbers[1]! = 1369
    rw [holo_numbers_code062]
    decide
  · exact row_decode_of_list_query directData 1369 (sortPair 24 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 61) 10 2 4 1 62
      masks024 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[62]!.signs[1]! = 1
    rw [holo_signs_code062]
    decide
  · exact Or.inl rfl

theorem holo_row_code062_index002 :
    HoloNaturalRow directData (62 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 62 2 1489 (sortPair 27 58) 1
  · change directData.holoMaps[62]!.pairNumbers[2]! = 1489
    rw [holo_numbers_code062]
    decide
  · exact row_decode_of_list_query directData 1489 (sortPair 27 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 58) 6 2 8 1 62
      masks027 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[62]!.signs[2]! = 1
    rw [holo_signs_code062]
    decide
  · exact Or.inl rfl

theorem holo_rows_code062 :
    ∀ i : Fin ((holoCoordinates directData).gram 62).dimension,
      HoloRowSound directData (62 : Fin 256) i := by
  apply holo_rows_of_natural directData 62 3 holo_dimension_code062
  intro j
  fin_cases j
  · exact holo_row_code062_index000
  · exact holo_row_code062_index001
  · exact holo_row_code062_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
