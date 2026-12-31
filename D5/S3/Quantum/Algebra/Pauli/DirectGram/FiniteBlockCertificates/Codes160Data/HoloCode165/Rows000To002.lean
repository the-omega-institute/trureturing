/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode165/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code165 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode165/Rows000To002.holo_rows_code165
   digest: Exact holo_rows_code165 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code165Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code165_index000 :
    HoloNaturalRow directData (165 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 165 0 487 (sortPair 7 46) 1
  · change directData.holoMaps[165]!.pairNumbers[0]! = 487
    rw [holo_numbers_code165]
    decide
  · exact row_decode_of_list_query directData 487 (sortPair 7 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 46) 4 8 1 2 165
      masks007 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[165]!.signs[0]! = 1
    rw [holo_signs_code165]
    decide
  · exact Or.inl rfl

theorem holo_row_code165_index001 :
    HoloNaturalRow directData (165 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 165 1 1691 (sortPair 33 41) 1
  · change directData.holoMaps[165]!.pairNumbers[1]! = 1691
    rw [holo_numbers_code165]
    decide
  · exact row_decode_of_list_query directData 1691 (sortPair 33 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 41) 0 10 5 0 165
      masks033 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[165]!.signs[1]! = 1
    rw [holo_signs_code165]
    decide
  · exact Or.inl rfl

theorem holo_row_code165_index002 :
    HoloNaturalRow directData (165 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 165 2 1723 (sortPair 34 40) 1
  · change directData.holoMaps[165]!.pairNumbers[2]! = 1723
    rw [holo_numbers_code165]
    decide
  · exact row_decode_of_list_query directData 1723 (sortPair 34 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 40) 4 2 1 8 165
      masks034 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[165]!.signs[2]! = 1
    rw [holo_signs_code165]
    decide
  · exact Or.inl rfl

theorem holo_rows_code165 :
    ∀ i : Fin ((holoCoordinates directData).gram 165).dimension,
      HoloRowSound directData (165 : Fin 256) i := by
  apply holo_rows_of_natural directData 165 3 holo_dimension_code165
  intro j
  fin_cases j
  · exact holo_row_code165_index000
  · exact holo_row_code165_index001
  · exact holo_row_code165_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
