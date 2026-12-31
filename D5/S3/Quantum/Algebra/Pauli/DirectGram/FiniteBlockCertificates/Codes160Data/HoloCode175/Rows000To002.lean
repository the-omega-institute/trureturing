/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode175/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code175 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/HoloCode175/Rows000To002.holo_rows_code175
   digest: Exact holo_rows_code175 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.Code175Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code175_index000 :
    HoloNaturalRow directData (175 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 175 0 426 (sortPair 6 45) 1
  · change directData.holoMaps[175]!.pairNumbers[0]! = 426
    rw [holo_numbers_code175]
    decide
  · exact row_decode_of_list_query directData 426 (sortPair 6 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 45) 12 8 3 2 175
      masks006 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[175]!.signs[0]! = 1
    rw [holo_signs_code175]
    decide
  · exact Or.inl rfl

theorem holo_row_code175_index001 :
    HoloNaturalRow directData (175 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 175 1 1391 (sortPair 25 41) 1
  · change directData.holoMaps[175]!.pairNumbers[1]! = 1391
    rw [holo_numbers_code175]
    decide
  · exact row_decode_of_list_query directData 1391 (sortPair 25 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 41) 10 10 5 0 175
      masks025 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[175]!.signs[1]! = 1
    rw [holo_signs_code175]
    decide
  · exact Or.inl rfl

theorem holo_row_code175_index002 :
    HoloNaturalRow directData (175 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 175 2 1470 (sortPair 27 39) 1
  · change directData.holoMaps[175]!.pairNumbers[2]! = 1470
    rw [holo_numbers_code175]
    decide
  · exact row_decode_of_list_query directData 1470 (sortPair 27 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 39) 6 2 9 8 175
      masks027 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[175]!.signs[2]! = 1
    rw [holo_signs_code175]
    decide
  · exact Or.inl rfl

theorem holo_rows_code175 :
    ∀ i : Fin ((holoCoordinates directData).gram 175).dimension,
      HoloRowSound directData (175 : Fin 256) i := by
  apply holo_rows_of_natural directData 175 3 holo_dimension_code175
  intro j
  fin_cases j
  · exact holo_row_code175_index000
  · exact holo_row_code175_index001
  · exact holo_row_code175_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
