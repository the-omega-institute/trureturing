/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode245/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code245 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode245/Rows000To002.holo_rows_code245
   digest: Exact holo_rows_code245 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code245Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code245_index000 :
    HoloNaturalRow directData (245 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 245 0 727 (sortPair 11 56) 1
  · change directData.holoMaps[245]!.pairNumbers[0]! = 727
    rw [holo_numbers_code245]
    decide
  · exact row_decode_of_list_query directData 727 (sortPair 11 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 56) 4 12 1 3 245
      masks011 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[245]!.signs[0]! = 1
    rw [holo_signs_code245]
    decide
  · exact Or.inl rfl

theorem holo_row_code245_index001 :
    HoloNaturalRow directData (245 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 245 1 1702 (sortPair 33 52) 1
  · change directData.holoMaps[245]!.pairNumbers[1]! = 1702
    rw [holo_numbers_code245]
    decide
  · exact row_decode_of_list_query directData 1702 (sortPair 33 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 52) 0 10 5 5 245
      masks033 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[245]!.signs[1]! = 1
    rw [holo_signs_code245]
    decide
  · exact Or.inl rfl

theorem holo_row_code245_index002 :
    HoloNaturalRow directData (245 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 245 2 1765 (sortPair 35 50) 1
  · change directData.holoMaps[245]!.pairNumbers[2]! = 1765
    rw [holo_numbers_code245]
    decide
  · exact row_decode_of_list_query directData 1765 (sortPair 35 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 50) 4 6 1 9 245
      masks035 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[245]!.signs[2]! = 1
    rw [holo_signs_code245]
    decide
  · exact Or.inl rfl

theorem holo_rows_code245 :
    ∀ i : Fin ((holoCoordinates directData).gram 245).dimension,
      HoloRowSound directData (245 : Fin 256) i := by
  apply holo_rows_of_natural directData 245 3 holo_dimension_code245
  intro j
  fin_cases j
  · exact holo_row_code245_index000
  · exact holo_row_code245_index001
  · exact holo_row_code245_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
