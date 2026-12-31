/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode210/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code210 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/HoloCode210/Rows000To002.holo_rows_code210
   digest: Exact holo_rows_code210 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.Code210Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code210_index000 :
    HoloNaturalRow directData (210 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 210 0 949 (sortPair 15 64) 1
  · change directData.holoMaps[210]!.pairNumbers[0]! = 949
    rw [holo_numbers_code210]
    decide
  · exact row_decode_of_list_query directData 949 (sortPair 15 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 64) 0 12 2 1 210
      masks015 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[210]!.signs[0]! = 1
    rw [holo_signs_code210]
    decide
  · exact Or.inl rfl

theorem holo_row_code210_index001 :
    HoloNaturalRow directData (210 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 210 1 1146 (sortPair 19 63) 1
  · change directData.holoMaps[210]!.pairNumbers[1]! = 1146
    rw [holo_numbers_code210]
    decide
  · exact row_decode_of_list_query directData 1146 (sortPair 19 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 63) 2 8 0 5 210
      masks019 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[210]!.signs[1]! = 1
    rw [holo_signs_code210]
    decide
  · exact Or.inl rfl

theorem holo_row_code210_index002 :
    HoloNaturalRow directData (210 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 210 2 1281 (sortPair 22 60) 1
  · change directData.holoMaps[210]!.pairNumbers[2]! = 1281
    rw [holo_numbers_code210]
    decide
  · exact row_decode_of_list_query directData 1281 (sortPair 22 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 60) 2 4 0 9 210
      masks022 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[210]!.signs[2]! = 1
    rw [holo_signs_code210]
    decide
  · exact Or.inl rfl

theorem holo_rows_code210 :
    ∀ i : Fin ((holoCoordinates directData).gram 210).dimension,
      HoloRowSound directData (210 : Fin 256) i := by
  apply holo_rows_of_natural directData 210 3 holo_dimension_code210
  intro j
  fin_cases j
  · exact holo_row_code210_index000
  · exact holo_row_code210_index001
  · exact holo_row_code210_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
