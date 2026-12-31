/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode121/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code121 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/HoloCode121/Rows000To002.holo_rows_code121
   digest: Exact holo_rows_code121 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.Code121Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code121_index000 :
    HoloNaturalRow directData (121 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 121 0 836 (sortPair 13 56) 1
  · change directData.holoMaps[121]!.pairNumbers[0]! = 836
    rw [holo_numbers_code121]
    decide
  · exact row_decode_of_list_query directData 836 (sortPair 13 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 56) 8 4 1 3 121
      masks013 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[121]!.signs[0]! = 1
    rw [holo_signs_code121]
    decide
  · exact Or.inl rfl

theorem holo_row_code121_index001 :
    HoloNaturalRow directData (121 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 121 1 1634 (sortPair 31 53) 1
  · change directData.holoMaps[121]!.pairNumbers[1]! = 1634
    rw [holo_numbers_code121]
    decide
  · exact row_decode_of_list_query directData 1634 (sortPair 31 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 53) 8 2 1 5 121
      masks031 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[121]!.signs[1]! = 1
    rw [holo_signs_code121]
    decide
  · exact Or.inl rfl

theorem holo_row_code121_index002 :
    HoloNaturalRow directData (121 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 121 2 1794 (sortPair 36 48) 1
  · change directData.holoMaps[121]!.pairNumbers[2]! = 1794
    rw [holo_numbers_code121]
    decide
  · exact row_decode_of_list_query directData 1794 (sortPair 36 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 48) 0 6 9 1 121
      masks036 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[121]!.signs[2]! = 1
    rw [holo_signs_code121]
    decide
  · exact Or.inl rfl

theorem holo_rows_code121 :
    ∀ i : Fin ((holoCoordinates directData).gram 121).dimension,
      HoloRowSound directData (121 : Fin 256) i := by
  apply holo_rows_of_natural directData 121 3 holo_dimension_code121
  intro j
  fin_cases j
  · exact holo_row_code121_index000
  · exact holo_row_code121_index001
  · exact holo_row_code121_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
