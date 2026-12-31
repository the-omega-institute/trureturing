/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode211/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code211 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode211/Rows000To002.holo_rows_code211
   digest: Exact holo_rows_code211 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code211Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code211_index000 :
    HoloNaturalRow directData (211 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 211 0 939 (sortPair 15 54) 1
  · change directData.holoMaps[211]!.pairNumbers[0]! = 939
    rw [holo_numbers_code211]
    decide
  · exact row_decode_of_list_query directData 939 (sortPair 15 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 54) 0 12 3 1 211
      masks015 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[211]!.signs[0]! = 1
    rw [holo_signs_code211]
    decide
  · exact Or.inl rfl

theorem holo_row_code211_index001 :
    HoloNaturalRow directData (211 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 211 1 1136 (sortPair 19 53) 1
  · change directData.holoMaps[211]!.pairNumbers[1]! = 1136
    rw [holo_numbers_code211]
    decide
  · exact row_decode_of_list_query directData 1136 (sortPair 19 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 53) 2 8 1 5 211
      masks019 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[211]!.signs[1]! = 1
    rw [holo_signs_code211]
    decide
  · exact Or.inl rfl

theorem holo_row_code211_index002 :
    HoloNaturalRow directData (211 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 211 2 1271 (sortPair 22 50) 1
  · change directData.holoMaps[211]!.pairNumbers[2]! = 1271
    rw [holo_numbers_code211]
    decide
  · exact row_decode_of_list_query directData 1271 (sortPair 22 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 50) 2 4 1 9 211
      masks022 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[211]!.signs[2]! = 1
    rw [holo_signs_code211]
    decide
  · exact Or.inl rfl

theorem holo_rows_code211 :
    ∀ i : Fin ((holoCoordinates directData).gram 211).dimension,
      HoloRowSound directData (211 : Fin 256) i := by
  apply holo_rows_of_natural directData 211 3 holo_dimension_code211
  intro j
  fin_cases j
  · exact holo_row_code211_index000
  · exact holo_row_code211_index001
  · exact holo_row_code211_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
