/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode218/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code218 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode218/Rows000To002.holo_rows_code218
   digest: Exact holo_rows_code218 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code218Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code218_index000 :
    HoloNaturalRow directData (218 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 218 0 897 (sortPair 14 64) 1
  · change directData.holoMaps[218]!.pairNumbers[0]! = 897
    rw [holo_numbers_code218]
    decide
  · exact row_decode_of_list_query directData 897 (sortPair 14 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 64) 8 12 2 1 218
      masks014 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[218]!.signs[0]! = 1
    rw [holo_signs_code218]
    decide
  · exact Or.inl rfl

theorem holo_row_code218_index001 :
    HoloNaturalRow directData (218 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 218 1 1098 (sortPair 18 63) 1
  · change directData.holoMaps[218]!.pairNumbers[1]! = 1098
    rw [holo_numbers_code218]
    decide
  · exact row_decode_of_list_query directData 1098 (sortPair 18 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 63) 10 8 0 5 218
      masks018 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[218]!.signs[1]! = 1
    rw [holo_signs_code218]
    decide
  · exact Or.inl rfl

theorem holo_row_code218_index002 :
    HoloNaturalRow directData (218 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 218 2 1280 (sortPair 22 59) 1
  · change directData.holoMaps[218]!.pairNumbers[2]! = 1280
    rw [holo_numbers_code218]
    decide
  · exact row_decode_of_list_query directData 1280 (sortPair 22 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 59) 2 4 8 9 218
      masks022 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[218]!.signs[2]! = 1
    rw [holo_signs_code218]
    decide
  · exact Or.inl rfl

theorem holo_rows_code218 :
    ∀ i : Fin ((holoCoordinates directData).gram 218).dimension,
      HoloRowSound directData (218 : Fin 256) i := by
  apply holo_rows_of_natural directData 218 3 holo_dimension_code218
  intro j
  fin_cases j
  · exact holo_row_code218_index000
  · exact holo_row_code218_index001
  · exact holo_row_code218_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
