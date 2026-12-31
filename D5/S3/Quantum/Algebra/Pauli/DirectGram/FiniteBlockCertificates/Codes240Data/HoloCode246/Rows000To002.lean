/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode246/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code246 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode246/Rows000To002.holo_rows_code246
   digest: Exact holo_rows_code246 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code246Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code246_index000 :
    HoloNaturalRow directData (246 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 246 0 736 (sortPair 11 65) 1
  · change directData.holoMaps[246]!.pairNumbers[0]! = 736
    rw [holo_numbers_code246]
    decide
  · exact row_decode_of_list_query directData 736 (sortPair 11 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 65) 4 12 2 3 246
      masks011 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[246]!.signs[0]! = 1
    rw [holo_signs_code246]
    decide
  · exact Or.inl rfl

theorem holo_row_code246_index001 :
    HoloNaturalRow directData (246 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 246 1 1453 (sortPair 26 62) 1
  · change directData.holoMaps[246]!.pairNumbers[1]! = 1453
    rw [holo_numbers_code246]
    decide
  · exact row_decode_of_list_query directData 1453 (sortPair 26 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 62) 2 10 4 5 246
      masks026 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[246]!.signs[1]! = 1
    rw [holo_signs_code246]
    decide
  · exact Or.inl rfl

theorem holo_row_code246_index002 :
    HoloNaturalRow directData (246 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 246 2 1530 (sortPair 28 60) 1
  · change directData.holoMaps[246]!.pairNumbers[2]! = 1530
    rw [holo_numbers_code246]
    decide
  · exact row_decode_of_list_query directData 1530 (sortPair 28 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 60) 6 6 0 9 246
      masks028 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[246]!.signs[2]! = 1
    rw [holo_signs_code246]
    decide
  · exact Or.inl rfl

theorem holo_rows_code246 :
    ∀ i : Fin ((holoCoordinates directData).gram 246).dimension,
      HoloRowSound directData (246 : Fin 256) i := by
  apply holo_rows_of_natural directData 246 3 holo_dimension_code246
  intro j
  fin_cases j
  · exact holo_row_code246_index000
  · exact holo_row_code246_index001
  · exact holo_row_code246_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
