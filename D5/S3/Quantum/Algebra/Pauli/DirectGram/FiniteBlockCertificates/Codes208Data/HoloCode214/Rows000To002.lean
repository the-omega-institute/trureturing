/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode214/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code214 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode214/Rows000To002.holo_rows_code214
   digest: Exact holo_rows_code214 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code214Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code214_index000 :
    HoloNaturalRow directData (214 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 214 0 735 (sortPair 11 64) 1
  · change directData.holoMaps[214]!.pairNumbers[0]! = 735
    rw [holo_numbers_code214]
    decide
  · exact row_decode_of_list_query directData 735 (sortPair 11 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 64) 4 12 2 1 214
      masks011 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[214]!.signs[0]! = 1
    rw [holo_signs_code214]
    decide
  · exact Or.inl rfl

theorem holo_row_code214_index001 :
    HoloNaturalRow directData (214 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 214 1 1145 (sortPair 19 62) 1
  · change directData.holoMaps[214]!.pairNumbers[1]! = 1145
    rw [holo_numbers_code214]
    decide
  · exact row_decode_of_list_query directData 1145 (sortPair 19 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 62) 2 8 4 5 214
      masks019 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[214]!.signs[1]! = 1
    rw [holo_signs_code214]
    decide
  · exact Or.inl rfl

theorem holo_row_code214_index002 :
    HoloNaturalRow directData (214 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 214 2 1236 (sortPair 21 60) 1
  · change directData.holoMaps[214]!.pairNumbers[2]! = 1236
    rw [holo_numbers_code214]
    decide
  · exact row_decode_of_list_query directData 1236 (sortPair 21 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 60) 6 4 0 9 214
      masks021 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[214]!.signs[2]! = 1
    rw [holo_signs_code214]
    decide
  · exact Or.inl rfl

theorem holo_rows_code214 :
    ∀ i : Fin ((holoCoordinates directData).gram 214).dimension,
      HoloRowSound directData (214 : Fin 256) i := by
  apply holo_rows_of_natural directData 214 3 holo_dimension_code214
  intro j
  fin_cases j
  · exact holo_row_code214_index000
  · exact holo_row_code214_index001
  · exact holo_row_code214_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
