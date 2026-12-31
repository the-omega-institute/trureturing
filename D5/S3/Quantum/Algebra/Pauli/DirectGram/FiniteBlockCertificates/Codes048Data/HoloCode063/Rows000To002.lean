/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode063/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code063 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/HoloCode063/Rows000To002.holo_rows_code063
   digest: Exact holo_rows_code063 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.Code063Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code063_index000 :
    HoloNaturalRow directData (63 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 63 0 375 (sortPair 5 55) 1
  · change directData.holoMaps[63]!.pairNumbers[0]! = 375
    rw [holo_numbers_code063]
    decide
  · exact row_decode_of_list_query directData 375 (sortPair 5 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 55) 12 0 3 3 63
      masks005 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[63]!.signs[0]! = 1
    rw [holo_signs_code063]
    decide
  · exact Or.inl rfl

theorem holo_row_code063_index001 :
    HoloNaturalRow directData (63 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 63 1 1359 (sortPair 24 51) 1
  · change directData.holoMaps[63]!.pairNumbers[1]! = 1359
    rw [holo_numbers_code063]
    decide
  · exact row_decode_of_list_query directData 1359 (sortPair 24 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 51) 10 2 5 1 63
      masks024 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[63]!.signs[1]! = 1
    rw [holo_signs_code063]
    decide
  · exact Or.inl rfl

theorem holo_row_code063_index002 :
    HoloNaturalRow directData (63 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 63 2 1479 (sortPair 27 48) 1
  · change directData.holoMaps[63]!.pairNumbers[2]! = 1479
    rw [holo_numbers_code063]
    decide
  · exact row_decode_of_list_query directData 1479 (sortPair 27 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 48) 6 2 9 1 63
      masks027 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[63]!.signs[2]! = 1
    rw [holo_signs_code063]
    decide
  · exact Or.inl rfl

theorem holo_rows_code063 :
    ∀ i : Fin ((holoCoordinates directData).gram 63).dimension,
      HoloRowSound directData (63 : Fin 256) i := by
  apply holo_rows_of_natural directData 63 3 holo_dimension_code063
  intro j
  fin_cases j
  · exact holo_row_code063_index000
  · exact holo_row_code063_index001
  · exact holo_row_code063_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
