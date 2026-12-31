/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode250/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code250 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode250/Rows000To002.holo_rows_code250
   digest: Exact holo_rows_code250 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code250Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code250_index000 :
    HoloNaturalRow directData (250 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 250 0 898 (sortPair 14 65) 1
  · change directData.holoMaps[250]!.pairNumbers[0]! = 898
    rw [holo_numbers_code250]
    decide
  · exact row_decode_of_list_query directData 898 (sortPair 14 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 65) 8 12 2 3 250
      masks014 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[250]!.signs[0]! = 1
    rw [holo_signs_code250]
    decide
  · exact Or.inl rfl

theorem holo_row_code250_index001 :
    HoloNaturalRow directData (250 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 250 1 1413 (sortPair 25 63) 1
  · change directData.holoMaps[250]!.pairNumbers[1]! = 1413
    rw [holo_numbers_code250]
    decide
  · exact row_decode_of_list_query directData 1413 (sortPair 25 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 63) 10 10 0 5 250
      masks025 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[250]!.signs[1]! = 1
    rw [holo_signs_code250]
    decide
  · exact Or.inl rfl

theorem holo_row_code250_index002 :
    HoloNaturalRow directData (250 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 250 2 1567 (sortPair 29 59) 1
  · change directData.holoMaps[250]!.pairNumbers[2]! = 1567
    rw [holo_numbers_code250]
    decide
  · exact row_decode_of_list_query directData 1567 (sortPair 29 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 59) 2 6 8 9 250
      masks029 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[250]!.signs[2]! = 1
    rw [holo_signs_code250]
    decide
  · exact Or.inl rfl

theorem holo_rows_code250 :
    ∀ i : Fin ((holoCoordinates directData).gram 250).dimension,
      HoloRowSound directData (250 : Fin 256) i := by
  apply holo_rows_of_natural directData 250 3 holo_dimension_code250
  intro j
  fin_cases j
  · exact holo_row_code250_index000
  · exact holo_row_code250_index001
  · exact holo_row_code250_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
