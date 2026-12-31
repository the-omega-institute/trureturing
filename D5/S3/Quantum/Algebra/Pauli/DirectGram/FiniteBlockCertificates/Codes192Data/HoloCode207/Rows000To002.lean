/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode207/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code207 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/HoloCode207/Rows000To002.holo_rows_code207
   digest: Exact holo_rows_code207 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.Code207Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code207_index000 :
    HoloNaturalRow directData (207 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 207 0 659 (sortPair 10 44) 1
  · change directData.holoMaps[207]!.pairNumbers[0]! = 659
    rw [holo_numbers_code207]
    decide
  · exact row_decode_of_list_query directData 659 (sortPair 10 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 44) 12 12 3 0 207
      masks010 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[207]!.signs[0]! = 1
    rw [holo_signs_code207]
    decide
  · exact Or.inl rfl

theorem holo_row_code207_index001 :
    HoloNaturalRow directData (207 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 207 1 1077 (sortPair 18 42) 1
  · change directData.holoMaps[207]!.pairNumbers[1]! = 1077
    rw [holo_numbers_code207]
    decide
  · exact row_decode_of_list_query directData 1077 (sortPair 18 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 42) 10 8 5 4 207
      masks018 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[207]!.signs[1]! = 1
    rw [holo_signs_code207]
    decide
  · exact Or.inl rfl

theorem holo_row_code207_index002 :
    HoloNaturalRow directData (207 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 207 2 1215 (sortPair 21 39) 1
  · change directData.holoMaps[207]!.pairNumbers[2]! = 1215
    rw [holo_numbers_code207]
    decide
  · exact row_decode_of_list_query directData 1215 (sortPair 21 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 39) 6 4 9 8 207
      masks021 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[207]!.signs[2]! = 1
    rw [holo_signs_code207]
    decide
  · exact Or.inl rfl

theorem holo_rows_code207 :
    ∀ i : Fin ((holoCoordinates directData).gram 207).dimension,
      HoloRowSound directData (207 : Fin 256) i := by
  apply holo_rows_of_natural directData 207 3 holo_dimension_code207
  intro j
  fin_cases j
  · exact holo_row_code207_index000
  · exact holo_row_code207_index001
  · exact holo_row_code207_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
