/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode249/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code249 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode249/Rows000To002.holo_rows_code249
   digest: Exact holo_rows_code249 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code249Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code249_index000 :
    HoloNaturalRow directData (249 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 249 0 889 (sortPair 14 56) 1
  · change directData.holoMaps[249]!.pairNumbers[0]! = 889
    rw [holo_numbers_code249]
    decide
  · exact row_decode_of_list_query directData 889 (sortPair 14 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 56) 8 12 1 3 249
      masks014 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[249]!.signs[0]! = 1
    rw [holo_signs_code249]
    decide
  · exact Or.inl rfl

theorem holo_row_code249_index001 :
    HoloNaturalRow directData (249 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 249 1 1669 (sortPair 32 53) 1
  · change directData.holoMaps[249]!.pairNumbers[1]! = 1669
    rw [holo_numbers_code249]
    decide
  · exact row_decode_of_list_query directData 1669 (sortPair 32 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 53) 8 10 1 5 249
      masks032 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[249]!.signs[1]! = 1
    rw [holo_signs_code249]
    decide
  · exact Or.inl rfl

theorem holo_row_code249_index002 :
    HoloNaturalRow directData (249 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 249 2 1795 (sortPair 36 49) 1
  · change directData.holoMaps[249]!.pairNumbers[2]! = 1795
    rw [holo_numbers_code249]
    decide
  · exact row_decode_of_list_query directData 1795 (sortPair 36 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 49) 0 6 9 9 249
      masks036 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[249]!.signs[2]! = 1
    rw [holo_signs_code249]
    decide
  · exact Or.inl rfl

theorem holo_rows_code249 :
    ∀ i : Fin ((holoCoordinates directData).gram 249).dimension,
      HoloRowSound directData (249 : Fin 256) i := by
  apply holo_rows_of_natural directData 249 3 holo_dimension_code249
  intro j
  fin_cases j
  · exact holo_row_code249_index000
  · exact holo_row_code249_index001
  · exact holo_row_code249_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
