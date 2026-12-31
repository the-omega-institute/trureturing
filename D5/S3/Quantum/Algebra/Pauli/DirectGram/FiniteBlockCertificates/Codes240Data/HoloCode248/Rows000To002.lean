/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode248/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code248 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode248/Rows000To002.holo_rows_code248
   digest: Exact holo_rows_code248 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code248Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code248_index000 :
    HoloNaturalRow directData (248 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 248 0 899 (sortPair 14 66) 1
  · change directData.holoMaps[248]!.pairNumbers[0]! = 899
    rw [holo_numbers_code248]
    decide
  · exact row_decode_of_list_query directData 899 (sortPair 14 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 66) 8 12 0 3 248
      masks014 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[248]!.signs[0]! = 1
    rw [holo_signs_code248]
    decide
  · exact Or.inl rfl

theorem holo_row_code248_index001 :
    HoloNaturalRow directData (248 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 248 1 1679 (sortPair 32 63) 1
  · change directData.holoMaps[248]!.pairNumbers[1]! = 1679
    rw [holo_numbers_code248]
    decide
  · exact row_decode_of_list_query directData 1679 (sortPair 32 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 63) 8 10 0 5 248
      masks032 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[248]!.signs[1]! = 1
    rw [holo_signs_code248]
    decide
  · exact Or.inl rfl

theorem holo_row_code248_index002 :
    HoloNaturalRow directData (248 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 248 2 1805 (sortPair 36 59) 1
  · change directData.holoMaps[248]!.pairNumbers[2]! = 1805
    rw [holo_numbers_code248]
    decide
  · exact row_decode_of_list_query directData 1805 (sortPair 36 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 59) 0 6 8 9 248
      masks036 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[248]!.signs[2]! = 1
    rw [holo_signs_code248]
    decide
  · exact Or.inl rfl

theorem holo_rows_code248 :
    ∀ i : Fin ((holoCoordinates directData).gram 248).dimension,
      HoloRowSound directData (248 : Fin 256) i := by
  apply holo_rows_of_natural directData 248 3 holo_dimension_code248
  intro j
  fin_cases j
  · exact holo_row_code248_index000
  · exact holo_row_code248_index001
  · exact holo_row_code248_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
