/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode199/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code199 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode199/Rows000To002.holo_rows_code199
   digest: Exact holo_rows_code199 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code199Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code199_index000 :
    HoloNaturalRow directData (199 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 199 0 715 (sortPair 11 44) 1
  · change directData.holoMaps[199]!.pairNumbers[0]! = 715
    rw [holo_numbers_code199]
    decide
  · exact row_decode_of_list_query directData 715 (sortPair 11 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 44) 4 12 3 0 199
      masks011 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[199]!.signs[0]! = 1
    rw [holo_signs_code199]
    decide
  · exact Or.inl rfl

theorem holo_row_code199_index001 :
    HoloNaturalRow directData (199 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 199 1 1125 (sortPair 19 42) 1
  · change directData.holoMaps[199]!.pairNumbers[1]! = 1125
    rw [holo_numbers_code199]
    decide
  · exact row_decode_of_list_query directData 1125 (sortPair 19 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 42) 2 8 5 4 199
      masks019 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[199]!.signs[1]! = 1
    rw [holo_signs_code199]
    decide
  · exact Or.inl rfl

theorem holo_row_code199_index002 :
    HoloNaturalRow directData (199 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 199 2 1216 (sortPair 21 40) 1
  · change directData.holoMaps[199]!.pairNumbers[2]! = 1216
    rw [holo_numbers_code199]
    decide
  · exact row_decode_of_list_query directData 1216 (sortPair 21 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 40) 6 4 1 8 199
      masks021 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[199]!.signs[2]! = 1
    rw [holo_signs_code199]
    decide
  · exact Or.inl rfl

theorem holo_rows_code199 :
    ∀ i : Fin ((holoCoordinates directData).gram 199).dimension,
      HoloRowSound directData (199 : Fin 256) i := by
  apply holo_rows_of_natural directData 199 3 holo_dimension_code199
  intro j
  fin_cases j
  · exact holo_row_code199_index000
  · exact holo_row_code199_index001
  · exact holo_row_code199_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
