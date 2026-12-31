/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode223/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code223 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode223/Rows000To002.holo_rows_code223
   digest: Exact holo_rows_code223 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code223Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code223_index000 :
    HoloNaturalRow directData (223 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 223 0 669 (sortPair 10 54) 1
  · change directData.holoMaps[223]!.pairNumbers[0]! = 669
    rw [holo_numbers_code223]
    decide
  · exact row_decode_of_list_query directData 669 (sortPair 10 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 54) 12 12 3 1 223
      masks010 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[223]!.signs[0]! = 1
    rw [holo_signs_code223]
    decide
  · exact Or.inl rfl

theorem holo_row_code223_index001 :
    HoloNaturalRow directData (223 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 223 1 1087 (sortPair 18 52) 1
  · change directData.holoMaps[223]!.pairNumbers[1]! = 1087
    rw [holo_numbers_code223]
    decide
  · exact row_decode_of_list_query directData 1087 (sortPair 18 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 52) 10 8 5 5 223
      masks018 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[223]!.signs[1]! = 1
    rw [holo_signs_code223]
    decide
  · exact Or.inl rfl

theorem holo_row_code223_index002 :
    HoloNaturalRow directData (223 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 223 2 1225 (sortPair 21 49) 1
  · change directData.holoMaps[223]!.pairNumbers[2]! = 1225
    rw [holo_numbers_code223]
    decide
  · exact row_decode_of_list_query directData 1225 (sortPair 21 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 49) 6 4 9 9 223
      masks021 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[223]!.signs[2]! = 1
    rw [holo_signs_code223]
    decide
  · exact Or.inl rfl

theorem holo_rows_code223 :
    ∀ i : Fin ((holoCoordinates directData).gram 223).dimension,
      HoloRowSound directData (223 : Fin 256) i := by
  apply holo_rows_of_natural directData 223 3 holo_dimension_code223
  intro j
  fin_cases j
  · exact holo_row_code223_index000
  · exact holo_row_code223_index001
  · exact holo_row_code223_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
