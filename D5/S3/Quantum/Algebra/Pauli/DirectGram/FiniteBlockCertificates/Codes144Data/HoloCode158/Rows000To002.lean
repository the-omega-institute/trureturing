/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode158/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code158 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/HoloCode158/Rows000To002.holo_rows_code158
   digest: Exact holo_rows_code158 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.Code158Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code158_index000 :
    HoloNaturalRow directData (158 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 158 0 445 (sortPair 6 64) 1
  · change directData.holoMaps[158]!.pairNumbers[0]! = 445
    rw [holo_numbers_code158]
    decide
  · exact row_decode_of_list_query directData 445 (sortPair 6 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 64) 12 8 2 1 158
      masks006 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[158]!.signs[0]! = 1
    rw [holo_signs_code158]
    decide
  · exact Or.inl rfl

theorem holo_row_code158_index001 :
    HoloNaturalRow directData (158 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 158 1 1096 (sortPair 18 61) 1
  · change directData.holoMaps[158]!.pairNumbers[1]! = 1096
    rw [holo_numbers_code158]
    decide
  · exact row_decode_of_list_query directData 1096 (sortPair 18 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 61) 10 8 4 1 158
      masks018 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[158]!.signs[1]! = 1
    rw [holo_signs_code158]
    decide
  · exact Or.inl rfl

theorem holo_row_code158_index002 :
    HoloNaturalRow directData (158 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 158 2 1189 (sortPair 20 59) 1
  · change directData.holoMaps[158]!.pairNumbers[2]! = 1189
    rw [holo_numbers_code158]
    decide
  · exact row_decode_of_list_query directData 1189 (sortPair 20 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 59) 6 0 8 9 158
      masks020 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[158]!.signs[2]! = 1
    rw [holo_signs_code158]
    decide
  · exact Or.inl rfl

theorem holo_rows_code158 :
    ∀ i : Fin ((holoCoordinates directData).gram 158).dimension,
      HoloRowSound directData (158 : Fin 256) i := by
  apply holo_rows_of_natural directData 158 3 holo_dimension_code158
  intro j
  fin_cases j
  · exact holo_row_code158_index000
  · exact holo_row_code158_index001
  · exact holo_row_code158_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
