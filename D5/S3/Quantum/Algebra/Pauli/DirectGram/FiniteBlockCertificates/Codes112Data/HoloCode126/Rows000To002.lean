/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode126/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code126 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode126/Rows000To002.holo_rows_code126
   digest: Exact holo_rows_code126 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code126Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code126_index000 :
    HoloNaturalRow directData (126 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 126 0 623 (sortPair 9 65) 1
  · change directData.holoMaps[126]!.pairNumbers[0]! = 623
    rw [holo_numbers_code126]
    decide
  · exact row_decode_of_list_query directData 623 (sortPair 9 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 65) 12 4 2 3 126
      masks009 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[126]!.signs[0]! = 1
    rw [holo_signs_code126]
    decide
  · exact Or.inl rfl

theorem holo_row_code126_index001 :
    HoloNaturalRow directData (126 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 126 1 1370 (sortPair 24 62) 1
  · change directData.holoMaps[126]!.pairNumbers[1]! = 1370
    rw [holo_numbers_code126]
    decide
  · exact row_decode_of_list_query directData 1370 (sortPair 24 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 62) 10 2 4 5 126
      masks024 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[126]!.signs[1]! = 1
    rw [holo_signs_code126]
    decide
  · exact Or.inl rfl

theorem holo_row_code126_index002 :
    HoloNaturalRow directData (126 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 126 2 1528 (sortPair 28 58) 1
  · change directData.holoMaps[126]!.pairNumbers[2]! = 1528
    rw [holo_numbers_code126]
    decide
  · exact row_decode_of_list_query directData 1528 (sortPair 28 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 58) 6 6 8 1 126
      masks028 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[126]!.signs[2]! = 1
    rw [holo_signs_code126]
    decide
  · exact Or.inl rfl

theorem holo_rows_code126 :
    ∀ i : Fin ((holoCoordinates directData).gram 126).dimension,
      HoloRowSound directData (126 : Fin 256) i := by
  apply holo_rows_of_natural directData 126 3 holo_dimension_code126
  intro j
  fin_cases j
  · exact holo_row_code126_index000
  · exact holo_row_code126_index001
  · exact holo_row_code126_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
