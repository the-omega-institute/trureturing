/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode252/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code252 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode252/Rows000To002.holo_rows_code252
   digest: Exact holo_rows_code252 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code252Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code252_index000 :
    HoloNaturalRow directData (252 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 252 0 681 (sortPair 10 66) 1
  · change directData.holoMaps[252]!.pairNumbers[0]! = 681
    rw [holo_numbers_code252]
    decide
  · exact row_decode_of_list_query directData 681 (sortPair 10 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 66) 12 12 0 3 252
      masks010 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[252]!.signs[0]! = 1
    rw [holo_signs_code252]
    decide
  · exact Or.inl rfl

theorem holo_row_code252_index001 :
    HoloNaturalRow directData (252 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 252 1 1678 (sortPair 32 62) 1
  · change directData.holoMaps[252]!.pairNumbers[1]! = 1678
    rw [holo_numbers_code252]
    decide
  · exact row_decode_of_list_query directData 1678 (sortPair 32 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 62) 8 10 4 5 252
      masks032 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[252]!.signs[1]! = 1
    rw [holo_signs_code252]
    decide
  · exact Or.inl rfl

theorem holo_row_code252_index002 :
    HoloNaturalRow directData (252 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 252 2 1774 (sortPair 35 59) 1
  · change directData.holoMaps[252]!.pairNumbers[2]! = 1774
    rw [holo_numbers_code252]
    decide
  · exact row_decode_of_list_query directData 1774 (sortPair 35 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 59) 4 6 8 9 252
      masks035 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[252]!.signs[2]! = 1
    rw [holo_signs_code252]
    decide
  · exact Or.inl rfl

theorem holo_rows_code252 :
    ∀ i : Fin ((holoCoordinates directData).gram 252).dimension,
      HoloRowSound directData (252 : Fin 256) i := by
  apply holo_rows_of_natural directData 252 3 holo_dimension_code252
  intro j
  fin_cases j
  · exact holo_row_code252_index000
  · exact holo_row_code252_index001
  · exact holo_row_code252_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
