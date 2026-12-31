/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode150/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code150 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode150/Rows000To002.holo_rows_code150
   digest: Exact holo_rows_code150 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code150Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code150_index000 :
    HoloNaturalRow directData (150 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 150 0 505 (sortPair 7 64) 1
  · change directData.holoMaps[150]!.pairNumbers[0]! = 505
    rw [holo_numbers_code150]
    decide
  · exact row_decode_of_list_query directData 505 (sortPair 7 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 64) 4 8 2 1 150
      masks007 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[150]!.signs[0]! = 1
    rw [holo_signs_code150]
    decide
  · exact Or.inl rfl

theorem holo_row_code150_index001 :
    HoloNaturalRow directData (150 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 150 1 1144 (sortPair 19 61) 1
  · change directData.holoMaps[150]!.pairNumbers[1]! = 1144
    rw [holo_numbers_code150]
    decide
  · exact row_decode_of_list_query directData 1144 (sortPair 19 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 61) 2 8 4 1 150
      masks019 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[150]!.signs[1]! = 1
    rw [holo_signs_code150]
    decide
  · exact Or.inl rfl

theorem holo_row_code150_index002 :
    HoloNaturalRow directData (150 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 150 2 1190 (sortPair 20 60) 1
  · change directData.holoMaps[150]!.pairNumbers[2]! = 1190
    rw [holo_numbers_code150]
    decide
  · exact row_decode_of_list_query directData 1190 (sortPair 20 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 60) 6 0 0 9 150
      masks020 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[150]!.signs[2]! = 1
    rw [holo_signs_code150]
    decide
  · exact Or.inl rfl

theorem holo_rows_code150 :
    ∀ i : Fin ((holoCoordinates directData).gram 150).dimension,
      HoloRowSound directData (150 : Fin 256) i := by
  apply holo_rows_of_natural directData 150 3 holo_dimension_code150
  intro j
  fin_cases j
  · exact holo_row_code150_index000
  · exact holo_row_code150_index001
  · exact holo_row_code150_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
