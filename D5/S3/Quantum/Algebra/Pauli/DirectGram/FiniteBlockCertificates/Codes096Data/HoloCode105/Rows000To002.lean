/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode105/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code105 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/HoloCode105/Rows000To002.holo_rows_code105
   digest: Exact holo_rows_code105 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes096Data.Code105Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code105_index000 :
    HoloNaturalRow directData (105 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 105 0 826 (sortPair 13 46) 1
  · change directData.holoMaps[105]!.pairNumbers[0]! = 826
    rw [holo_numbers_code105]
    decide
  · exact row_decode_of_list_query directData 826 (sortPair 13 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 46) 8 4 1 2 105
      masks013 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[105]!.signs[0]! = 1
    rw [holo_signs_code105]
    decide
  · exact Or.inl rfl

theorem holo_row_code105_index001 :
    HoloNaturalRow directData (105 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 105 1 1624 (sortPair 31 43) 1
  · change directData.holoMaps[105]!.pairNumbers[1]! = 1624
    rw [holo_numbers_code105]
    decide
  · exact row_decode_of_list_query directData 1624 (sortPair 31 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 43) 8 2 1 4 105
      masks031 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[105]!.signs[1]! = 1
    rw [holo_signs_code105]
    decide
  · exact Or.inl rfl

theorem holo_row_code105_index002 :
    HoloNaturalRow directData (105 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 105 2 1784 (sortPair 36 38) 1
  · change directData.holoMaps[105]!.pairNumbers[2]! = 1784
    rw [holo_numbers_code105]
    decide
  · exact row_decode_of_list_query directData 1784 (sortPair 36 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 38) 0 6 9 0 105
      masks036 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[105]!.signs[2]! = 1
    rw [holo_signs_code105]
    decide
  · exact Or.inl rfl

theorem holo_rows_code105 :
    ∀ i : Fin ((holoCoordinates directData).gram 105).dimension,
      HoloRowSound directData (105 : Fin 256) i := by
  apply holo_rows_of_natural directData 105 3 holo_dimension_code105
  intro j
  fin_cases j
  · exact holo_row_code105_index000
  · exact holo_row_code105_index001
  · exact holo_row_code105_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
