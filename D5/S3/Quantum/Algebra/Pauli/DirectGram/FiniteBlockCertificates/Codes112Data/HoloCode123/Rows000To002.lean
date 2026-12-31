/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode123/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code123 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode123/Rows000To002.holo_rows_code123
   digest: Exact holo_rows_code123 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code123Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code123_index000 :
    HoloNaturalRow directData (123 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 123 0 835 (sortPair 13 55) 1
  · change directData.holoMaps[123]!.pairNumbers[0]! = 835
    rw [holo_numbers_code123]
    decide
  · exact row_decode_of_list_query directData 835 (sortPair 13 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 55) 8 4 3 3 123
      masks013 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[123]!.signs[0]! = 1
    rw [holo_signs_code123]
    decide
  · exact Or.inl rfl

theorem holo_row_code123_index001 :
    HoloNaturalRow directData (123 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 123 1 1361 (sortPair 24 53) 1
  · change directData.holoMaps[123]!.pairNumbers[1]! = 1361
    rw [holo_numbers_code123]
    decide
  · exact row_decode_of_list_query directData 1361 (sortPair 24 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 53) 10 2 1 5 123
      masks024 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[123]!.signs[1]! = 1
    rw [holo_signs_code123]
    decide
  · exact Or.inl rfl

theorem holo_row_code123_index002 :
    HoloNaturalRow directData (123 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 123 2 1556 (sortPair 29 48) 1
  · change directData.holoMaps[123]!.pairNumbers[2]! = 1556
    rw [holo_numbers_code123]
    decide
  · exact row_decode_of_list_query directData 1556 (sortPair 29 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 48) 2 6 9 1 123
      masks029 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[123]!.signs[2]! = 1
    rw [holo_signs_code123]
    decide
  · exact Or.inl rfl

theorem holo_rows_code123 :
    ∀ i : Fin ((holoCoordinates directData).gram 123).dimension,
      HoloRowSound directData (123 : Fin 256) i := by
  apply holo_rows_of_natural directData 123 3 holo_dimension_code123
  intro j
  fin_cases j
  · exact holo_row_code123_index000
  · exact holo_row_code123_index001
  · exact holo_row_code123_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
