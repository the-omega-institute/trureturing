/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode237/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code237 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/HoloCode237/Rows000To002.holo_rows_code237
   digest: Exact holo_rows_code237 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.Code237Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code237_index000 :
    HoloNaturalRow directData (237 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 237 0 661 (sortPair 10 46) 1
  · change directData.holoMaps[237]!.pairNumbers[0]! = 661
    rw [holo_numbers_code237]
    decide
  · exact row_decode_of_list_query directData 661 (sortPair 10 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 46) 12 12 1 2 237
      masks010 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[237]!.signs[0]! = 1
    rw [holo_signs_code237]
    decide
  · exact Or.inl rfl

theorem holo_row_code237_index001 :
    HoloNaturalRow directData (237 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 237 1 1658 (sortPair 32 42) 1
  · change directData.holoMaps[237]!.pairNumbers[1]! = 1658
    rw [holo_numbers_code237]
    decide
  · exact row_decode_of_list_query directData 1658 (sortPair 32 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 42) 8 10 5 4 237
      masks032 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[237]!.signs[1]! = 1
    rw [holo_signs_code237]
    decide
  · exact Or.inl rfl

theorem holo_row_code237_index002 :
    HoloNaturalRow directData (237 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 237 2 1754 (sortPair 35 39) 1
  · change directData.holoMaps[237]!.pairNumbers[2]! = 1754
    rw [holo_numbers_code237]
    decide
  · exact row_decode_of_list_query directData 1754 (sortPair 35 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 39) 4 6 9 8 237
      masks035 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[237]!.signs[2]! = 1
    rw [holo_signs_code237]
    decide
  · exact Or.inl rfl

theorem holo_rows_code237 :
    ∀ i : Fin ((holoCoordinates directData).gram 237).dimension,
      HoloRowSound directData (237 : Fin 256) i := by
  apply holo_rows_of_natural directData 237 3 holo_dimension_code237
  intro j
  fin_cases j
  · exact holo_row_code237_index000
  · exact holo_row_code237_index001
  · exact holo_row_code237_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
