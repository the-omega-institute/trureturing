/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode253/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code253 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode253/Rows000To002.holo_rows_code253
   digest: Exact holo_rows_code253 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code253Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code253_index000 :
    HoloNaturalRow directData (253 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 253 0 671 (sortPair 10 56) 1
  · change directData.holoMaps[253]!.pairNumbers[0]! = 671
    rw [holo_numbers_code253]
    decide
  · exact row_decode_of_list_query directData 671 (sortPair 10 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 56) 12 12 1 3 253
      masks010 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[253]!.signs[0]! = 1
    rw [holo_signs_code253]
    decide
  · exact Or.inl rfl

theorem holo_row_code253_index001 :
    HoloNaturalRow directData (253 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 253 1 1668 (sortPair 32 52) 1
  · change directData.holoMaps[253]!.pairNumbers[1]! = 1668
    rw [holo_numbers_code253]
    decide
  · exact row_decode_of_list_query directData 1668 (sortPair 32 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 52) 8 10 5 5 253
      masks032 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[253]!.signs[1]! = 1
    rw [holo_signs_code253]
    decide
  · exact Or.inl rfl

theorem holo_row_code253_index002 :
    HoloNaturalRow directData (253 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 253 2 1764 (sortPair 35 49) 1
  · change directData.holoMaps[253]!.pairNumbers[2]! = 1764
    rw [holo_numbers_code253]
    decide
  · exact row_decode_of_list_query directData 1764 (sortPair 35 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 49) 4 6 9 9 253
      masks035 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[253]!.signs[2]! = 1
    rw [holo_signs_code253]
    decide
  · exact Or.inl rfl

theorem holo_rows_code253 :
    ∀ i : Fin ((holoCoordinates directData).gram 253).dimension,
      HoloRowSound directData (253 : Fin 256) i := by
  apply holo_rows_of_natural directData 253 3 holo_dimension_code253
  intro j
  fin_cases j
  · exact holo_row_code253_index000
  · exact holo_row_code253_index001
  · exact holo_row_code253_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
