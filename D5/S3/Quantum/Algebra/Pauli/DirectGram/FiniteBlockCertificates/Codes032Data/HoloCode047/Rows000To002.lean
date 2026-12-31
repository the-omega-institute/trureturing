/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode047/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code047 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/HoloCode047/Rows000To002.holo_rows_code047
   digest: Exact holo_rows_code047 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.Code047Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code047_index000 :
    HoloNaturalRow directData (47 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 47 0 365 (sortPair 5 45) 1
  · change directData.holoMaps[47]!.pairNumbers[0]! = 365
    rw [holo_numbers_code047]
    decide
  · exact row_decode_of_list_query directData 365 (sortPair 5 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 45) 12 0 3 2 47
      masks005 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[47]!.signs[0]! = 1
    rw [holo_signs_code047]
    decide
  · exact Or.inl rfl

theorem holo_row_code047_index001 :
    HoloNaturalRow directData (47 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 47 1 1349 (sortPair 24 41) 1
  · change directData.holoMaps[47]!.pairNumbers[1]! = 1349
    rw [holo_numbers_code047]
    decide
  · exact row_decode_of_list_query directData 1349 (sortPair 24 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 41) 10 2 5 0 47
      masks024 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[47]!.signs[1]! = 1
    rw [holo_signs_code047]
    decide
  · exact Or.inl rfl

theorem holo_row_code047_index002 :
    HoloNaturalRow directData (47 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 47 2 1469 (sortPair 27 38) 1
  · change directData.holoMaps[47]!.pairNumbers[2]! = 1469
    rw [holo_numbers_code047]
    decide
  · exact row_decode_of_list_query directData 1469 (sortPair 27 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 38) 6 2 9 0 47
      masks027 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[47]!.signs[2]! = 1
    rw [holo_signs_code047]
    decide
  · exact Or.inl rfl

theorem holo_rows_code047 :
    ∀ i : Fin ((holoCoordinates directData).gram 47).dimension,
      HoloRowSound directData (47 : Fin 256) i := by
  apply holo_rows_of_natural directData 47 3 holo_dimension_code047
  intro j
  fin_cases j
  · exact holo_row_code047_index000
  · exact holo_row_code047_index001
  · exact holo_row_code047_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
