/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode135/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code135 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode135/Rows000To002.holo_rows_code135
   digest: Exact holo_rows_code135 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code135Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code135_index000 :
    HoloNaturalRow directData (135 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 135 0 485 (sortPair 7 44) 1
  · change directData.holoMaps[135]!.pairNumbers[0]! = 485
    rw [holo_numbers_code135]
    decide
  · exact row_decode_of_list_query directData 485 (sortPair 7 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 44) 4 8 3 0 135
      masks007 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[135]!.signs[0]! = 1
    rw [holo_signs_code135]
    decide
  · exact Or.inl rfl

theorem holo_row_code135_index001 :
    HoloNaturalRow directData (135 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 135 1 1124 (sortPair 19 41) 1
  · change directData.holoMaps[135]!.pairNumbers[1]! = 1124
    rw [holo_numbers_code135]
    decide
  · exact row_decode_of_list_query directData 1124 (sortPair 19 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 41) 2 8 5 0 135
      masks019 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[135]!.signs[1]! = 1
    rw [holo_signs_code135]
    decide
  · exact Or.inl rfl

theorem holo_row_code135_index002 :
    HoloNaturalRow directData (135 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 135 2 1170 (sortPair 20 40) 1
  · change directData.holoMaps[135]!.pairNumbers[2]! = 1170
    rw [holo_numbers_code135]
    decide
  · exact row_decode_of_list_query directData 1170 (sortPair 20 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 40) 6 0 1 8 135
      masks020 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[135]!.signs[2]! = 1
    rw [holo_signs_code135]
    decide
  · exact Or.inl rfl

theorem holo_rows_code135 :
    ∀ i : Fin ((holoCoordinates directData).gram 135).dimension,
      HoloRowSound directData (135 : Fin 256) i := by
  apply holo_rows_of_natural directData 135 3 holo_dimension_code135
  intro j
  fin_cases j
  · exact holo_row_code135_index000
  · exact holo_row_code135_index001
  · exact holo_row_code135_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
