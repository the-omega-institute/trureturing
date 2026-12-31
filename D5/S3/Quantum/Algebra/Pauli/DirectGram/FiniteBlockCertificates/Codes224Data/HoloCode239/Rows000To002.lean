/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode239/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code239 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode239/Rows000To002.holo_rows_code239
   digest: Exact holo_rows_code239 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code239Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code239_index000 :
    HoloNaturalRow directData (239 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 239 0 660 (sortPair 10 45) 1
  · change directData.holoMaps[239]!.pairNumbers[0]! = 660
    rw [holo_numbers_code239]
    decide
  · exact row_decode_of_list_query directData 660 (sortPair 10 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 45) 12 12 3 2 239
      masks010 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[239]!.signs[0]! = 1
    rw [holo_signs_code239]
    decide
  · exact Or.inl rfl

theorem holo_row_code239_index001 :
    HoloNaturalRow directData (239 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 239 1 1392 (sortPair 25 42) 1
  · change directData.holoMaps[239]!.pairNumbers[1]! = 1392
    rw [holo_numbers_code239]
    decide
  · exact row_decode_of_list_query directData 1392 (sortPair 25 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 42) 10 10 5 4 239
      masks025 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[239]!.signs[1]! = 1
    rw [holo_signs_code239]
    decide
  · exact Or.inl rfl

theorem holo_row_code239_index002 :
    HoloNaturalRow directData (239 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 239 2 1509 (sortPair 28 39) 1
  · change directData.holoMaps[239]!.pairNumbers[2]! = 1509
    rw [holo_numbers_code239]
    decide
  · exact row_decode_of_list_query directData 1509 (sortPair 28 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 39) 6 6 9 8 239
      masks028 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[239]!.signs[2]! = 1
    rw [holo_signs_code239]
    decide
  · exact Or.inl rfl

theorem holo_rows_code239 :
    ∀ i : Fin ((holoCoordinates directData).gram 239).dimension,
      HoloRowSound directData (239 : Fin 256) i := by
  apply holo_rows_of_natural directData 239 3 holo_dimension_code239
  intro j
  fin_cases j
  · exact holo_row_code239_index000
  · exact holo_row_code239_index001
  · exact holo_row_code239_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
