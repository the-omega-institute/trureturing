/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode031/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code031 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/HoloCode031/Rows000To002.holo_rows_code031
   digest: Exact holo_rows_code031 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.Code031Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code031_index000 :
    HoloNaturalRow directData (31 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 31 0 374 (sortPair 5 54) 1
  · change directData.holoMaps[31]!.pairNumbers[0]! = 374
    rw [holo_numbers_code031]
    decide
  · exact row_decode_of_list_query directData 374 (sortPair 5 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 54) 12 0 3 1 31
      masks005 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[31]!.signs[0]! = 1
    rw [holo_signs_code031]
    decide
  · exact Or.inl rfl

theorem holo_row_code031_index001 :
    HoloNaturalRow directData (31 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 31 1 1037 (sortPair 17 51) 1
  · change directData.holoMaps[31]!.pairNumbers[1]! = 1037
    rw [holo_numbers_code031]
    decide
  · exact row_decode_of_list_query directData 1037 (sortPair 17 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 51) 10 0 5 1 31
      masks017 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[31]!.signs[1]! = 1
    rw [holo_signs_code031]
    decide
  · exact Or.inl rfl

theorem holo_row_code031_index002 :
    HoloNaturalRow directData (31 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 31 2 1178 (sortPair 20 48) 1
  · change directData.holoMaps[31]!.pairNumbers[2]! = 1178
    rw [holo_numbers_code031]
    decide
  · exact row_decode_of_list_query directData 1178 (sortPair 20 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 48) 6 0 9 1 31
      masks020 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[31]!.signs[2]! = 1
    rw [holo_signs_code031]
    decide
  · exact Or.inl rfl

theorem holo_rows_code031 :
    ∀ i : Fin ((holoCoordinates directData).gram 31).dimension,
      HoloRowSound directData (31 : Fin 256) i := by
  apply holo_rows_of_natural directData 31 3 holo_dimension_code031
  intro j
  fin_cases j
  · exact holo_row_code031_index000
  · exact holo_row_code031_index001
  · exact holo_row_code031_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
