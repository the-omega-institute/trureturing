/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode240/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code240 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode240/Rows000To002.holo_rows_code240
   digest: Exact holo_rows_code240 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code240Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code240_index000 :
    HoloNaturalRow directData (240 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 240 0 951 (sortPair 15 66) 1
  · change directData.holoMaps[240]!.pairNumbers[0]! = 951
    rw [holo_numbers_code240]
    decide
  · exact row_decode_of_list_query directData 951 (sortPair 15 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 66) 0 12 0 3 240
      masks015 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[240]!.signs[0]! = 1
    rw [holo_signs_code240]
    decide
  · exact Or.inl rfl

theorem holo_row_code240_index001 :
    HoloNaturalRow directData (240 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 240 1 1713 (sortPair 33 63) 1
  · change directData.holoMaps[240]!.pairNumbers[1]! = 1713
    rw [holo_numbers_code240]
    decide
  · exact row_decode_of_list_query directData 1713 (sortPair 33 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 63) 0 10 0 5 240
      masks033 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[240]!.signs[1]! = 1
    rw [holo_signs_code240]
    decide
  · exact Or.inl rfl

theorem holo_row_code240_index002 :
    HoloNaturalRow directData (240 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 240 2 1806 (sortPair 36 60) 1
  · change directData.holoMaps[240]!.pairNumbers[2]! = 1806
    rw [holo_numbers_code240]
    decide
  · exact row_decode_of_list_query directData 1806 (sortPair 36 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 60) 0 6 0 9 240
      masks036 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[240]!.signs[2]! = 1
    rw [holo_signs_code240]
    decide
  · exact Or.inl rfl

theorem holo_rows_code240 :
    ∀ i : Fin ((holoCoordinates directData).gram 240).dimension,
      HoloRowSound directData (240 : Fin 256) i := by
  apply holo_rows_of_natural directData 240 3 holo_dimension_code240
  intro j
  fin_cases j
  · exact holo_row_code240_index000
  · exact holo_row_code240_index001
  · exact holo_row_code240_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
