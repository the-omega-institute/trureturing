/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode124/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code124 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode124/Rows000To002.holo_rows_code124
   digest: Exact holo_rows_code124 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code124Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code124_index000 :
    HoloNaturalRow directData (124 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 124 0 624 (sortPair 9 66) 1
  · change directData.holoMaps[124]!.pairNumbers[0]! = 624
    rw [holo_numbers_code124]
    decide
  · exact row_decode_of_list_query directData 624 (sortPair 9 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 66) 12 4 0 3 124
      masks009 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[124]!.signs[0]! = 1
    rw [holo_signs_code124]
    decide
  · exact Or.inl rfl

theorem holo_row_code124_index001 :
    HoloNaturalRow directData (124 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 124 1 1643 (sortPair 31 62) 1
  · change directData.holoMaps[124]!.pairNumbers[1]! = 1643
    rw [holo_numbers_code124]
    decide
  · exact row_decode_of_list_query directData 1643 (sortPair 31 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 62) 8 2 4 5 124
      masks031 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[124]!.signs[1]! = 1
    rw [holo_signs_code124]
    decide
  · exact Or.inl rfl

theorem holo_row_code124_index002 :
    HoloNaturalRow directData (124 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 124 2 1773 (sortPair 35 58) 1
  · change directData.holoMaps[124]!.pairNumbers[2]! = 1773
    rw [holo_numbers_code124]
    decide
  · exact row_decode_of_list_query directData 1773 (sortPair 35 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 58) 4 6 8 1 124
      masks035 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[124]!.signs[2]! = 1
    rw [holo_signs_code124]
    decide
  · exact Or.inl rfl

theorem holo_rows_code124 :
    ∀ i : Fin ((holoCoordinates directData).gram 124).dimension,
      HoloRowSound directData (124 : Fin 256) i := by
  apply holo_rows_of_natural directData 124 3 holo_dimension_code124
  intro j
  fin_cases j
  · exact holo_row_code124_index000
  · exact holo_row_code124_index001
  · exact holo_row_code124_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
