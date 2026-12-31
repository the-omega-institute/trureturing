/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode122/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code122 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode122/Rows000To002.holo_rows_code122
   digest: Exact holo_rows_code122 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code122Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code122_index000 :
    HoloNaturalRow directData (122 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 122 0 845 (sortPair 13 65) 1
  · change directData.holoMaps[122]!.pairNumbers[0]! = 845
    rw [holo_numbers_code122]
    decide
  · exact row_decode_of_list_query directData 845 (sortPair 13 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 65) 8 4 2 3 122
      masks013 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[122]!.signs[0]! = 1
    rw [holo_signs_code122]
    decide
  · exact Or.inl rfl

theorem holo_row_code122_index001 :
    HoloNaturalRow directData (122 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 122 1 1371 (sortPair 24 63) 1
  · change directData.holoMaps[122]!.pairNumbers[1]! = 1371
    rw [holo_numbers_code122]
    decide
  · exact row_decode_of_list_query directData 1371 (sortPair 24 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 63) 10 2 0 5 122
      masks024 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[122]!.signs[1]! = 1
    rw [holo_signs_code122]
    decide
  · exact Or.inl rfl

theorem holo_row_code122_index002 :
    HoloNaturalRow directData (122 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 122 2 1566 (sortPair 29 58) 1
  · change directData.holoMaps[122]!.pairNumbers[2]! = 1566
    rw [holo_numbers_code122]
    decide
  · exact row_decode_of_list_query directData 1566 (sortPair 29 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 58) 2 6 8 1 122
      masks029 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[122]!.signs[2]! = 1
    rw [holo_signs_code122]
    decide
  · exact Or.inl rfl

theorem holo_rows_code122 :
    ∀ i : Fin ((holoCoordinates directData).gram 122).dimension,
      HoloRowSound directData (122 : Fin 256) i := by
  apply holo_rows_of_natural directData 122 3 holo_dimension_code122
  intro j
  fin_cases j
  · exact holo_row_code122_index000
  · exact holo_row_code122_index001
  · exact holo_row_code122_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
