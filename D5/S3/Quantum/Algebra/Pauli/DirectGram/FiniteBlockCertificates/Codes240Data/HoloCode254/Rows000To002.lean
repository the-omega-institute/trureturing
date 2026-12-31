/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode254/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code254 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode254/Rows000To002.holo_rows_code254
   digest: Exact holo_rows_code254 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code254Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code254_index000 :
    HoloNaturalRow directData (254 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 254 0 680 (sortPair 10 65) 1
  · change directData.holoMaps[254]!.pairNumbers[0]! = 680
    rw [holo_numbers_code254]
    decide
  · exact row_decode_of_list_query directData 680 (sortPair 10 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 65) 12 12 2 3 254
      masks010 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[254]!.signs[0]! = 1
    rw [holo_signs_code254]
    decide
  · exact Or.inl rfl

theorem holo_row_code254_index001 :
    HoloNaturalRow directData (254 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 254 1 1412 (sortPair 25 62) 1
  · change directData.holoMaps[254]!.pairNumbers[1]! = 1412
    rw [holo_numbers_code254]
    decide
  · exact row_decode_of_list_query directData 1412 (sortPair 25 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 62) 10 10 4 5 254
      masks025 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[254]!.signs[1]! = 1
    rw [holo_signs_code254]
    decide
  · exact Or.inl rfl

theorem holo_row_code254_index002 :
    HoloNaturalRow directData (254 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 254 2 1529 (sortPair 28 59) 1
  · change directData.holoMaps[254]!.pairNumbers[2]! = 1529
    rw [holo_numbers_code254]
    decide
  · exact row_decode_of_list_query directData 1529 (sortPair 28 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 59) 6 6 8 9 254
      masks028 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[254]!.signs[2]! = 1
    rw [holo_signs_code254]
    decide
  · exact Or.inl rfl

theorem holo_rows_code254 :
    ∀ i : Fin ((holoCoordinates directData).gram 254).dimension,
      HoloRowSound directData (254 : Fin 256) i := by
  apply holo_rows_of_natural directData 254 3 holo_dimension_code254
  intro j
  fin_cases j
  · exact holo_row_code254_index000
  · exact holo_row_code254_index001
  · exact holo_row_code254_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
