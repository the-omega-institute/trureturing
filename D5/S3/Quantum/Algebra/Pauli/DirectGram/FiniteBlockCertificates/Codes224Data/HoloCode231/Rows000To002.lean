/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode231/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code231 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode231/Rows000To002.holo_rows_code231
   digest: Exact holo_rows_code231 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code231Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code231_index000 :
    HoloNaturalRow directData (231 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 231 0 716 (sortPair 11 45) 1
  · change directData.holoMaps[231]!.pairNumbers[0]! = 716
    rw [holo_numbers_code231]
    decide
  · exact row_decode_of_list_query directData 716 (sortPair 11 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 45) 4 12 3 2 231
      masks011 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[231]!.signs[0]! = 1
    rw [holo_signs_code231]
    decide
  · exact Or.inl rfl

theorem holo_row_code231_index001 :
    HoloNaturalRow directData (231 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 231 1 1433 (sortPair 26 42) 1
  · change directData.holoMaps[231]!.pairNumbers[1]! = 1433
    rw [holo_numbers_code231]
    decide
  · exact row_decode_of_list_query directData 1433 (sortPair 26 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 42) 2 10 5 4 231
      masks026 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[231]!.signs[1]! = 1
    rw [holo_signs_code231]
    decide
  · exact Or.inl rfl

theorem holo_row_code231_index002 :
    HoloNaturalRow directData (231 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 231 2 1510 (sortPair 28 40) 1
  · change directData.holoMaps[231]!.pairNumbers[2]! = 1510
    rw [holo_numbers_code231]
    decide
  · exact row_decode_of_list_query directData 1510 (sortPair 28 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 40) 6 6 1 8 231
      masks028 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[231]!.signs[2]! = 1
    rw [holo_signs_code231]
    decide
  · exact Or.inl rfl

theorem holo_rows_code231 :
    ∀ i : Fin ((holoCoordinates directData).gram 231).dimension,
      HoloRowSound directData (231 : Fin 256) i := by
  apply holo_rows_of_natural directData 231 3 holo_dimension_code231
  intro j
  fin_cases j
  · exact holo_row_code231_index000
  · exact holo_row_code231_index001
  · exact holo_row_code231_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
