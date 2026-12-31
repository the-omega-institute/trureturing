/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode143/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code143 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/HoloCode143/Rows000To002.holo_rows_code143
   digest: Exact holo_rows_code143 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.Code143Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code143_index000 :
    HoloNaturalRow directData (143 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 143 0 425 (sortPair 6 44) 1
  · change directData.holoMaps[143]!.pairNumbers[0]! = 425
    rw [holo_numbers_code143]
    decide
  · exact row_decode_of_list_query directData 425 (sortPair 6 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 44) 12 8 3 0 143
      masks006 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[143]!.signs[0]! = 1
    rw [holo_signs_code143]
    decide
  · exact Or.inl rfl

theorem holo_row_code143_index001 :
    HoloNaturalRow directData (143 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 143 1 1076 (sortPair 18 41) 1
  · change directData.holoMaps[143]!.pairNumbers[1]! = 1076
    rw [holo_numbers_code143]
    decide
  · exact row_decode_of_list_query directData 1076 (sortPair 18 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 41) 10 8 5 0 143
      masks018 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[143]!.signs[1]! = 1
    rw [holo_signs_code143]
    decide
  · exact Or.inl rfl

theorem holo_row_code143_index002 :
    HoloNaturalRow directData (143 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 143 2 1169 (sortPair 20 39) 1
  · change directData.holoMaps[143]!.pairNumbers[2]! = 1169
    rw [holo_numbers_code143]
    decide
  · exact row_decode_of_list_query directData 1169 (sortPair 20 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 39) 6 0 9 8 143
      masks020 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[143]!.signs[2]! = 1
    rw [holo_signs_code143]
    decide
  · exact Or.inl rfl

theorem holo_rows_code143 :
    ∀ i : Fin ((holoCoordinates directData).gram 143).dimension,
      HoloRowSound directData (143 : Fin 256) i := by
  apply holo_rows_of_natural directData 143 3 holo_dimension_code143
  intro j
  fin_cases j
  · exact holo_row_code143_index000
  · exact holo_row_code143_index001
  · exact holo_row_code143_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
