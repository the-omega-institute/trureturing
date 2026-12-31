/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode251/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code251 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode251/Rows000To002.holo_rows_code251
   digest: Exact holo_rows_code251 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code251Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code251_index000 :
    HoloNaturalRow directData (251 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 251 0 888 (sortPair 14 55) 1
  · change directData.holoMaps[251]!.pairNumbers[0]! = 888
    rw [holo_numbers_code251]
    decide
  · exact row_decode_of_list_query directData 888 (sortPair 14 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 55) 8 12 3 3 251
      masks014 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[251]!.signs[0]! = 1
    rw [holo_signs_code251]
    decide
  · exact Or.inl rfl

theorem holo_row_code251_index001 :
    HoloNaturalRow directData (251 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 251 1 1403 (sortPair 25 53) 1
  · change directData.holoMaps[251]!.pairNumbers[1]! = 1403
    rw [holo_numbers_code251]
    decide
  · exact row_decode_of_list_query directData 1403 (sortPair 25 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 53) 10 10 1 5 251
      masks025 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[251]!.signs[1]! = 1
    rw [holo_signs_code251]
    decide
  · exact Or.inl rfl

theorem holo_row_code251_index002 :
    HoloNaturalRow directData (251 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 251 2 1557 (sortPair 29 49) 1
  · change directData.holoMaps[251]!.pairNumbers[2]! = 1557
    rw [holo_numbers_code251]
    decide
  · exact row_decode_of_list_query directData 1557 (sortPair 29 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 49) 2 6 9 9 251
      masks029 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[251]!.signs[2]! = 1
    rw [holo_signs_code251]
    decide
  · exact Or.inl rfl

theorem holo_rows_code251 :
    ∀ i : Fin ((holoCoordinates directData).gram 251).dimension,
      HoloRowSound directData (251 : Fin 256) i := by
  apply holo_rows_of_natural directData 251 3 holo_dimension_code251
  intro j
  fin_cases j
  · exact holo_row_code251_index000
  · exact holo_row_code251_index001
  · exact holo_row_code251_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
