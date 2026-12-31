/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode167/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code167 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode167/Rows000To002.holo_rows_code167
   digest: Exact holo_rows_code167 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code167Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code167_index000 :
    HoloNaturalRow directData (167 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 167 0 486 (sortPair 7 45) 1
  · change directData.holoMaps[167]!.pairNumbers[0]! = 486
    rw [holo_numbers_code167]
    decide
  · exact row_decode_of_list_query directData 486 (sortPair 7 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 45) 4 8 3 2 167
      masks007 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[167]!.signs[0]! = 1
    rw [holo_signs_code167]
    decide
  · exact Or.inl rfl

theorem holo_row_code167_index001 :
    HoloNaturalRow directData (167 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 167 1 1432 (sortPair 26 41) 1
  · change directData.holoMaps[167]!.pairNumbers[1]! = 1432
    rw [holo_numbers_code167]
    decide
  · exact row_decode_of_list_query directData 1432 (sortPair 26 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 41) 2 10 5 0 167
      masks026 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[167]!.signs[1]! = 1
    rw [holo_signs_code167]
    decide
  · exact Or.inl rfl

theorem holo_row_code167_index002 :
    HoloNaturalRow directData (167 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 167 2 1471 (sortPair 27 40) 1
  · change directData.holoMaps[167]!.pairNumbers[2]! = 1471
    rw [holo_numbers_code167]
    decide
  · exact row_decode_of_list_query directData 1471 (sortPair 27 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 40) 6 2 1 8 167
      masks027 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[167]!.signs[2]! = 1
    rw [holo_signs_code167]
    decide
  · exact Or.inl rfl

theorem holo_rows_code167 :
    ∀ i : Fin ((holoCoordinates directData).gram 167).dimension,
      HoloRowSound directData (167 : Fin 256) i := by
  apply holo_rows_of_natural directData 167 3 holo_dimension_code167
  intro j
  fin_cases j
  · exact holo_row_code167_index000
  · exact holo_row_code167_index001
  · exact holo_row_code167_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
