/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode180/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code180 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/HoloCode180/Rows000To002.holo_rows_code180
   digest: Exact holo_rows_code180 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.Code180Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code180_index000 :
    HoloNaturalRow directData (180 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 180 0 507 (sortPair 7 66) 1
  · change directData.holoMaps[180]!.pairNumbers[0]! = 507
    rw [holo_numbers_code180]
    decide
  · exact row_decode_of_list_query directData 507 (sortPair 7 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 66) 4 8 0 3 180
      masks007 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[180]!.signs[0]! = 1
    rw [holo_signs_code180]
    decide
  · exact Or.inl rfl

theorem holo_row_code180_index001 :
    HoloNaturalRow directData (180 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 180 1 1711 (sortPair 33 61) 1
  · change directData.holoMaps[180]!.pairNumbers[1]! = 1711
    rw [holo_numbers_code180]
    decide
  · exact row_decode_of_list_query directData 1711 (sortPair 33 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 61) 0 10 4 1 180
      masks033 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[180]!.signs[1]! = 1
    rw [holo_signs_code180]
    decide
  · exact Or.inl rfl

theorem holo_row_code180_index002 :
    HoloNaturalRow directData (180 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 180 2 1743 (sortPair 34 60) 1
  · change directData.holoMaps[180]!.pairNumbers[2]! = 1743
    rw [holo_numbers_code180]
    decide
  · exact row_decode_of_list_query directData 1743 (sortPair 34 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 60) 4 2 0 9 180
      masks034 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[180]!.signs[2]! = 1
    rw [holo_signs_code180]
    decide
  · exact Or.inl rfl

theorem holo_rows_code180 :
    ∀ i : Fin ((holoCoordinates directData).gram 180).dimension,
      HoloRowSound directData (180 : Fin 256) i := by
  apply holo_rows_of_natural directData 180 3 holo_dimension_code180
  intro j
  fin_cases j
  · exact holo_row_code180_index000
  · exact holo_row_code180_index001
  · exact holo_row_code180_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
