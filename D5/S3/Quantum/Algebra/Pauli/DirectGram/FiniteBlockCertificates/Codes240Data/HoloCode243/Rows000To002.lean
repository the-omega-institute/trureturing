/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode243/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code243 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode243/Rows000To002.holo_rows_code243
   digest: Exact holo_rows_code243 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code243Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code243_index000 :
    HoloNaturalRow directData (243 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 243 0 940 (sortPair 15 55) 1
  · change directData.holoMaps[243]!.pairNumbers[0]! = 940
    rw [holo_numbers_code243]
    decide
  · exact row_decode_of_list_query directData 940 (sortPair 15 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 55) 0 12 3 3 243
      masks015 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[243]!.signs[0]! = 1
    rw [holo_signs_code243]
    decide
  · exact Or.inl rfl

theorem holo_row_code243_index001 :
    HoloNaturalRow directData (243 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 243 1 1444 (sortPair 26 53) 1
  · change directData.holoMaps[243]!.pairNumbers[1]! = 1444
    rw [holo_numbers_code243]
    decide
  · exact row_decode_of_list_query directData 1444 (sortPair 26 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 53) 2 10 1 5 243
      masks026 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[243]!.signs[1]! = 1
    rw [holo_signs_code243]
    decide
  · exact Or.inl rfl

theorem holo_row_code243_index002 :
    HoloNaturalRow directData (243 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 243 2 1558 (sortPair 29 50) 1
  · change directData.holoMaps[243]!.pairNumbers[2]! = 1558
    rw [holo_numbers_code243]
    decide
  · exact row_decode_of_list_query directData 1558 (sortPair 29 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 50) 2 6 1 9 243
      masks029 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[243]!.signs[2]! = 1
    rw [holo_signs_code243]
    decide
  · exact Or.inl rfl

theorem holo_rows_code243 :
    ∀ i : Fin ((holoCoordinates directData).gram 243).dimension,
      HoloRowSound directData (243 : Fin 256) i := by
  apply holo_rows_of_natural directData 243 3 holo_dimension_code243
  intro j
  fin_cases j
  · exact holo_row_code243_index000
  · exact holo_row_code243_index001
  · exact holo_row_code243_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
