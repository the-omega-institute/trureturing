/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode244/Rows000To002
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code244 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/HoloCode244/Rows000To002.holo_rows_code244
   digest: Exact holo_rows_code244 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.Code244Facts
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code244_index000 :
    HoloNaturalRow directData (244 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 244 0 737 (sortPair 11 66) 1
  · change directData.holoMaps[244]!.pairNumbers[0]! = 737
    rw [holo_numbers_code244]
    decide
  · exact row_decode_of_list_query directData 737 (sortPair 11 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 66) 4 12 0 3 244
      masks011 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[244]!.signs[0]! = 1
    rw [holo_signs_code244]
    decide
  · exact Or.inl rfl

theorem holo_row_code244_index001 :
    HoloNaturalRow directData (244 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 244 1 1712 (sortPair 33 62) 1
  · change directData.holoMaps[244]!.pairNumbers[1]! = 1712
    rw [holo_numbers_code244]
    decide
  · exact row_decode_of_list_query directData 1712 (sortPair 33 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 62) 0 10 4 5 244
      masks033 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[244]!.signs[1]! = 1
    rw [holo_signs_code244]
    decide
  · exact Or.inl rfl

theorem holo_row_code244_index002 :
    HoloNaturalRow directData (244 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 244 2 1775 (sortPair 35 60) 1
  · change directData.holoMaps[244]!.pairNumbers[2]! = 1775
    rw [holo_numbers_code244]
    decide
  · exact row_decode_of_list_query directData 1775 (sortPair 35 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 60) 4 6 0 9 244
      masks035 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[244]!.signs[2]! = 1
    rw [holo_signs_code244]
    decide
  · exact Or.inl rfl

theorem holo_rows_code244 :
    ∀ i : Fin ((holoCoordinates directData).gram 244).dimension,
      HoloRowSound directData (244 : Fin 256) i := by
  apply holo_rows_of_natural directData 244 3 holo_dimension_code244
  intro j
  fin_cases j
  · exact holo_row_code244_index000
  · exact holo_row_code244_index001
  · exact holo_row_code244_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
