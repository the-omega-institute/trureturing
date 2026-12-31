/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode222/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code222 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode222/Rows000To002.holo_rows_code222
   digest: Exact holo_rows_code222 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code222Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code222_index000 :
    HoloNaturalRow directData (222 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 222 0 679 (sortPair 10 64) 1
  · change directData.holoMaps[222]!.pairNumbers[0]! = 679
    rw [holo_numbers_code222]
    decide
  · exact row_decode_of_list_query directData 679 (sortPair 10 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 64) 12 12 2 1 222
      masks010 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[222]!.signs[0]! = 1
    rw [holo_signs_code222]
    decide
  · exact Or.inl rfl

theorem holo_row_code222_index001 :
    HoloNaturalRow directData (222 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 222 1 1097 (sortPair 18 62) 1
  · change directData.holoMaps[222]!.pairNumbers[1]! = 1097
    rw [holo_numbers_code222]
    decide
  · exact row_decode_of_list_query directData 1097 (sortPair 18 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 62) 10 8 4 5 222
      masks018 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[222]!.signs[1]! = 1
    rw [holo_signs_code222]
    decide
  · exact Or.inl rfl

theorem holo_row_code222_index002 :
    HoloNaturalRow directData (222 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 222 2 1235 (sortPair 21 59) 1
  · change directData.holoMaps[222]!.pairNumbers[2]! = 1235
    rw [holo_numbers_code222]
    decide
  · exact row_decode_of_list_query directData 1235 (sortPair 21 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 59) 6 4 8 9 222
      masks021 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[222]!.signs[2]! = 1
    rw [holo_signs_code222]
    decide
  · exact Or.inl rfl

theorem holo_rows_code222 :
    ∀ i : Fin ((holoCoordinates directData).gram 222).dimension,
      HoloRowSound directData (222 : Fin 256) i := by
  apply holo_rows_of_natural directData 222 3 holo_dimension_code222
  intro j
  fin_cases j
  · exact holo_row_code222_index000
  · exact holo_row_code222_index001
  · exact holo_row_code222_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
