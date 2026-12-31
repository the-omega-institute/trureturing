/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode219/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code219 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode219/Rows000To002.holo_rows_code219
   digest: Exact holo_rows_code219 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code219Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code219_index000 :
    HoloNaturalRow directData (219 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 219 0 887 (sortPair 14 54) 1
  · change directData.holoMaps[219]!.pairNumbers[0]! = 887
    rw [holo_numbers_code219]
    decide
  · exact row_decode_of_list_query directData 887 (sortPair 14 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 54) 8 12 3 1 219
      masks014 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[219]!.signs[0]! = 1
    rw [holo_signs_code219]
    decide
  · exact Or.inl rfl

theorem holo_row_code219_index001 :
    HoloNaturalRow directData (219 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 219 1 1088 (sortPair 18 53) 1
  · change directData.holoMaps[219]!.pairNumbers[1]! = 1088
    rw [holo_numbers_code219]
    decide
  · exact row_decode_of_list_query directData 1088 (sortPair 18 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 53) 10 8 1 5 219
      masks018 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[219]!.signs[1]! = 1
    rw [holo_signs_code219]
    decide
  · exact Or.inl rfl

theorem holo_row_code219_index002 :
    HoloNaturalRow directData (219 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 219 2 1270 (sortPair 22 49) 1
  · change directData.holoMaps[219]!.pairNumbers[2]! = 1270
    rw [holo_numbers_code219]
    decide
  · exact row_decode_of_list_query directData 1270 (sortPair 22 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 49) 2 4 9 9 219
      masks022 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[219]!.signs[2]! = 1
    rw [holo_signs_code219]
    decide
  · exact Or.inl rfl

theorem holo_rows_code219 :
    ∀ i : Fin ((holoCoordinates directData).gram 219).dimension,
      HoloRowSound directData (219 : Fin 256) i := by
  apply holo_rows_of_natural directData 219 3 holo_dimension_code219
  intro j
  fin_cases j
  · exact holo_row_code219_index000
  · exact holo_row_code219_index001
  · exact holo_row_code219_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
