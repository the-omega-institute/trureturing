/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode127/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code127 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode127/Rows000To002.holo_rows_code127
   digest: Exact holo_rows_code127 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code127Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code127_index000 :
    HoloNaturalRow directData (127 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 127 0 613 (sortPair 9 55) 1
  · change directData.holoMaps[127]!.pairNumbers[0]! = 613
    rw [holo_numbers_code127]
    decide
  · exact row_decode_of_list_query directData 613 (sortPair 9 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 55) 12 4 3 3 127
      masks009 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[127]!.signs[0]! = 1
    rw [holo_signs_code127]
    decide
  · exact Or.inl rfl

theorem holo_row_code127_index001 :
    HoloNaturalRow directData (127 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 127 1 1360 (sortPair 24 52) 1
  · change directData.holoMaps[127]!.pairNumbers[1]! = 1360
    rw [holo_numbers_code127]
    decide
  · exact row_decode_of_list_query directData 1360 (sortPair 24 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 52) 10 2 5 5 127
      masks024 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[127]!.signs[1]! = 1
    rw [holo_signs_code127]
    decide
  · exact Or.inl rfl

theorem holo_row_code127_index002 :
    HoloNaturalRow directData (127 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 127 2 1518 (sortPair 28 48) 1
  · change directData.holoMaps[127]!.pairNumbers[2]! = 1518
    rw [holo_numbers_code127]
    decide
  · exact row_decode_of_list_query directData 1518 (sortPair 28 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 48) 6 6 9 1 127
      masks028 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[127]!.signs[2]! = 1
    rw [holo_signs_code127]
    decide
  · exact Or.inl rfl

theorem holo_rows_code127 :
    ∀ i : Fin ((holoCoordinates directData).gram 127).dimension,
      HoloRowSound directData (127 : Fin 256) i := by
  apply holo_rows_of_natural directData 127 3 holo_dimension_code127
  intro j
  fin_cases j
  · exact holo_row_code127_index000
  · exact holo_row_code127_index001
  · exact holo_row_code127_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
