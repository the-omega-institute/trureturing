/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode120/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code120 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode120/Rows000To002.holo_rows_code120
   digest: Exact holo_rows_code120 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code120Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code120_index000 :
    HoloNaturalRow directData (120 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 120 0 846 (sortPair 13 66) 1
  · change directData.holoMaps[120]!.pairNumbers[0]! = 846
    rw [holo_numbers_code120]
    decide
  · exact row_decode_of_list_query directData 846 (sortPair 13 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 66) 8 4 0 3 120
      masks013 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[120]!.signs[0]! = 1
    rw [holo_signs_code120]
    decide
  · exact Or.inl rfl

theorem holo_row_code120_index001 :
    HoloNaturalRow directData (120 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 120 1 1644 (sortPair 31 63) 1
  · change directData.holoMaps[120]!.pairNumbers[1]! = 1644
    rw [holo_numbers_code120]
    decide
  · exact row_decode_of_list_query directData 1644 (sortPair 31 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 63) 8 2 0 5 120
      masks031 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[120]!.signs[1]! = 1
    rw [holo_signs_code120]
    decide
  · exact Or.inl rfl

theorem holo_row_code120_index002 :
    HoloNaturalRow directData (120 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 120 2 1804 (sortPair 36 58) 1
  · change directData.holoMaps[120]!.pairNumbers[2]! = 1804
    rw [holo_numbers_code120]
    decide
  · exact row_decode_of_list_query directData 1804 (sortPair 36 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 58) 0 6 8 1 120
      masks036 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[120]!.signs[2]! = 1
    rw [holo_signs_code120]
    decide
  · exact Or.inl rfl

theorem holo_rows_code120 :
    ∀ i : Fin ((holoCoordinates directData).gram 120).dimension,
      HoloRowSound directData (120 : Fin 256) i := by
  apply holo_rows_of_natural directData 120 3 holo_dimension_code120
  intro j
  fin_cases j
  · exact holo_row_code120_index000
  · exact holo_row_code120_index001
  · exact holo_row_code120_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
