/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode241/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code241 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode241/Rows000To002.holo_rows_code241
   digest: Exact holo_rows_code241 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code241Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code241_index000 :
    HoloNaturalRow directData (241 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 241 0 941 (sortPair 15 56) 1
  · change directData.holoMaps[241]!.pairNumbers[0]! = 941
    rw [holo_numbers_code241]
    decide
  · exact row_decode_of_list_query directData 941 (sortPair 15 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 56) 0 12 1 3 241
      masks015 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[241]!.signs[0]! = 1
    rw [holo_signs_code241]
    decide
  · exact Or.inl rfl

theorem holo_row_code241_index001 :
    HoloNaturalRow directData (241 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 241 1 1703 (sortPair 33 53) 1
  · change directData.holoMaps[241]!.pairNumbers[1]! = 1703
    rw [holo_numbers_code241]
    decide
  · exact row_decode_of_list_query directData 1703 (sortPair 33 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 53) 0 10 1 5 241
      masks033 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[241]!.signs[1]! = 1
    rw [holo_signs_code241]
    decide
  · exact Or.inl rfl

theorem holo_row_code241_index002 :
    HoloNaturalRow directData (241 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 241 2 1796 (sortPair 36 50) 1
  · change directData.holoMaps[241]!.pairNumbers[2]! = 1796
    rw [holo_numbers_code241]
    decide
  · exact row_decode_of_list_query directData 1796 (sortPair 36 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 50) 0 6 1 9 241
      masks036 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[241]!.signs[2]! = 1
    rw [holo_signs_code241]
    decide
  · exact Or.inl rfl

theorem holo_rows_code241 :
    ∀ i : Fin ((holoCoordinates directData).gram 241).dimension,
      HoloRowSound directData (241 : Fin 256) i := by
  apply holo_rows_of_natural directData 241 3 holo_dimension_code241
  intro j
  fin_cases j
  · exact holo_row_code241_index000
  · exact holo_row_code241_index001
  · exact holo_row_code241_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
